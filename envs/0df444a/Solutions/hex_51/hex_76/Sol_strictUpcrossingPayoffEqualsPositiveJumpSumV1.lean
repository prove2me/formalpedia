-- Prove2me | solution 1 for strictUpcrossingPayoffEqualsPositiveJumpSumV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:11:12.822939+00:00
-- url     : https://prove2.me/submissions/6018bffd-d660-49a8-a714-c2e109177c90

import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open Set Filter
open scoped NNReal
set_option autoImplicit false
open scoped Topology ENNReal
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
    {Ω : Type} (X : NNReal → Ω → Real) (w : Ω)
    (x : Real) (h0 : X 0 w ≤ x) (t : NNReal) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    (Kyprianou.Ch05.PassageFinite X death x w ∧
      Kyprianou.Ch05.passageFiniteTime X death x w = t ∧ x < X t w) ↔
    (0 < t ∧ x < X t w ∧ ∀ s < t, X s w ≤ x) := by
  dsimp only
  let C : Set (WithTop NNReal) := (fun s : NNReal => (s : WithTop NNReal)) ''
    {s : NNReal | 0 < s ∧ (s : WithTop NNReal) < ⊤ ∧ x < X s w}
  have hb : BddBelow C := ⟨0,fun _ _ => bot_le⟩
  change (sInf C ≠ ⊤ ∧ (sInf C).untopD 0 = t ∧ x < X t w) ↔ _
  constructor
  · rintro ⟨hfin,he,hvt⟩
    have hpos : 0 < t := pos_of_ne_zero (fun e => (not_lt_of_ge (e ▸ h0)) hvt)
    have hsInf : sInf C = (t : WithTop NNReal) := by
      obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp hfin
      have htq : q = t := by
        simpa only [← hq, WithTop.untopD_coe] using he
      exact hq.symm.trans (congrArg (fun r : NNReal => (r : WithTop NNReal)) htq)
    refine ⟨hpos,hvt,fun s hs => le_of_not_gt ?_⟩
    intro hvs
    have hspos : 0 < s := pos_of_ne_zero (fun e => (not_lt_of_ge (e ▸ h0)) hvs)
    have hmem : (s : WithTop NNReal) ∈ C :=
      ⟨s,⟨hspos,WithTop.coe_lt_top _,hvs⟩,rfl⟩
    have hc := csInf_le hb hmem
    rw [hsInf] at hc
    exact (not_le_of_gt hs) (WithTop.coe_le_coe.mp hc)
  · rintro ⟨ht,hxt,hpre⟩
    have hmem : (t : WithTop NNReal) ∈ C :=
      ⟨t,⟨ht,WithTop.coe_lt_top _,hxt⟩,rfl⟩
    have hl : (t : WithTop NNReal) ≤ sInf C := by
      apply le_csInf ⟨_,hmem⟩
      rintro _ ⟨s,⟨_,_,hs⟩,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hst => (not_lt_of_ge (hpre s hst)) hs))
    have he : sInf C = (t : WithTop NNReal) := le_antisymm (csInf_le hb hmem) hl
    rw [he]
    exact ⟨WithTop.coe_ne_top,WithTop.untopD_coe _ _,hxt⟩

theorem solution
    {Ω : Type} (X Xleft : NNReal → Ω → Real) (w : Ω)
    (x : Real) (h0 : X 0 w ≤ x)
    (hLeft : ∀ t : NNReal, 0 < t → Tendsto (fun s => X s w)
      (nhdsWithin t (Iio t)) (nhds (Xleft t w)))
    (reward : NNReal → Real → ENNReal)
    (hReward : ∀ t z, Xleft t w + z ≤ x → reward t z = 0) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    let τ := Kyprianou.Ch05.passageFiniteTime X death x w
    (∑' t : NNReal, if
       (0 < t ∧ (∀ s < t, X s w ≤ x) ∧ Xleft t w < X t w)
      then reward t (X t w - Xleft t w) else 0) =
    if Kyprianou.Ch05.PassageFinite X death x w ∧ x < X τ w
      then reward τ (X τ w - Xleft τ w) else 0 := by
  dsimp only
  let death : Ω → WithTop NNReal := fun _ => ⊤
  let τ := Kyprianou.Ch05.passageFiniteTime X death x w
  let G (t : NNReal) := 0 < t ∧ (∀ s < t, X s w ≤ x) ∧ Xleft t w < X t w
  let B := Kyprianou.Ch05.PassageFinite X death x w ∧ x < X τ w
  let f (t : NNReal) := if G t then reward t (X t w - Xleft t w) else 0
  change ∑' t, f t = if B then _ else _
  have hz (t : NNReal) (hne : ¬(B ∧ t = τ)) : f t = 0 := by
    by_cases hg : G t
    · rw [show f t = reward t (X t w - Xleft t w) from if_pos hg]
      apply hReward
      rw [show Xleft t w + (X t w - Xleft t w) = X t w by ring]
      apply le_of_not_gt
      intro hxt
      obtain ⟨hFin,he,_⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x h0 t).2
        ⟨hg.1,hxt,hg.2.1⟩
      change τ = t at he
      exact hne ⟨⟨hFin,by rw [he]; exact hxt⟩,he.symm⟩
    · exact if_neg hg
  change (∑' t : NNReal, f t) = if B then reward τ (X τ w - Xleft τ w) else 0
  by_cases hb : B
  · rw [if_pos hb,tsum_eq_single τ (fun t h => hz t (fun h' => h h'.2))]
    obtain ⟨ht,hxt,hPre⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x h0 τ).1
      ⟨hb.1,rfl,hb.2⟩
    have hh : Tendsto Real.toNNReal (nhdsWithin (τ:Real) (Iio (τ:Real)))
        (nhdsWithin τ (Iio τ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (continuous_real_toNNReal.tendsto (τ:Real)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        by_cases hu0 : 0 ≤ u
        · exact (Real.toNNReal_lt_iff_lt_coe hu0).2 hu
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge hu0)]
          exact ht
    letI : (nhdsWithin (τ:Real) (Iio (τ:Real))).NeBot := nhdsWithin_Iio_neBot le_rfl
    letI : (nhdsWithin τ (Iio τ)).NeBot := hh.neBot
    have ev : ∀ᶠ s in nhdsWithin τ (Iio τ), s < τ := self_mem_nhdsWithin
    have hl : Xleft τ w ≤ x := le_of_tendsto (hLeft τ ht) (ev.mono hPre)
    exact if_pos ⟨ht,hPre,hl.trans_lt hxt⟩
  · rw [if_neg hb]
    have zero : f = 0 := funext fun t => hz t (fun h => hb h.1)
    simp [zero]
