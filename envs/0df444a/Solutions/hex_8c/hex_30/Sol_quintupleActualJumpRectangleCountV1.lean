-- Prove2me | solution 1 for quintupleActualJumpRectangleCountV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:52:40.6465+00:00
-- url     : https://prove2.me/submissions/d1a84fca-b2ec-4b46-99e0-7bd60b60473f

import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem solution
    {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω)
    (x : ℝ) (h0 : X 0 w = 0) (hx : 0 < x)
    (hXmeas : Measurable (fun t => X t w)) (hLmeas : Measurable (fun t => L t w))
    (hLeft : ∀ t : NNReal, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (hb : ∀ t : NNReal, BddAbove {y : ℝ | ∃ s : NNReal, s < t ∧ y = X s w})
    (G : NNReal → NNReal) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (hAu : Au ⊆ Ioi 0)
    (hK : MeasurableSet {q : ℝ × ℝ |
      let t := q.1.toNNReal
      let g := G t
      let H := sSup {y : ℝ | ∃ s : NNReal, s < t ∧ y = X s w}
      let D := H - L t w
      let V := x - H + D
      (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ H ∧ H ≤ x ∧ 0 ≤ D ∧
        (x - H) ∈ Ay ∧ V ∈ Av ∧ 0 < q.2 - V ∧ q.2 - V ∈ Au}) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    let τ := Kyprianou.Ch05.passageFiniteTime X death x w
    let H (t : NNReal) := sSup {y : ℝ | ∃ s : NNReal, s < t ∧ y = X s w}
    let K : Set (ℝ × ℝ) := {q |
      let t := q.1.toNNReal
      let g := G t
      let D := H t - L t w
      let V := x - H t + D
      (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ H t ∧ H t ≤ x ∧ 0 ≤ D ∧
        (x - H t) ∈ Ay ∧ V ∈ Av ∧ 0 < q.2 - V ∧ q.2 - V ∈ Au}
    Kyprianou.Ch04.pathJumpMeasure X L w K =
      if Kyprianou.Ch05.PassageFinite X death x w ∧
        (τ - G τ) ∈ At ∧ G τ ∈ As ∧ (X τ w - x) ∈ Au ∧ (x - L τ w) ∈ Av ∧ (x - H τ) ∈ Ay
      then 1 else 0 := by
  dsimp only
  let death : Ω → WithTop NNReal := fun _ => ⊤
  let τ := Kyprianou.Ch05.passageFiniteTime X death x w
  let H (t : NNReal) := sSup {y : ℝ | ∃ s : NNReal, s < t ∧ y = X s w}
  let B := Kyprianou.Ch05.PassageFinite X death x w ∧
    (τ - G τ) ∈ At ∧ G τ ∈ As ∧ (X τ w - x) ∈ Au ∧
    (x - L τ w) ∈ Av ∧ (x - H τ) ∈ Ay
  rw [Kyprianou.Ch04.pathJumpMeasureCountV1 X L w hXmeas hLmeas _ hK]
  have ht0 : X 0 w ≤ x := by rw [h0]; exact hx.le
  have hf (t : NNReal) (ht : 0 < t) :
      0 ≤ H t ∧ (H t ≤ x ↔ ∀ s < t, X s w ≤ x) ∧ L t w ≤ H t := by
    have hm : ∀ s < t, X s w ≤ H t := fun s hs => le_csSup (hb t) ⟨s,hs,rfl⟩
    have hh : 0 ≤ H t := by have h := hm 0 ht; rwa [h0] at h
    have hne : ({y : ℝ | ∃ s : NNReal, s < t ∧ y = X s w}).Nonempty := ⟨X 0 w,0,ht,rfl⟩
    have hT : Tendsto Real.toNNReal (𝓝[<] (t : ℝ)) (𝓝[<] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        by_cases hu0 : 0 ≤ u
        · exact (Real.toNNReal_lt_iff_lt_coe hu0).2 hu
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge hu0)]; exact ht
    letI : (𝓝[<] (t:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    letI : (𝓝[<] t).NeBot := hT.neBot
    refine ⟨hh,⟨fun h s hs => (hm s hs).trans h,?_⟩,?_⟩
    · intro h
      exact csSup_le hne (by rintro _ ⟨s,hs,rfl⟩; exact h s hs)
    · have hev : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
      exact le_of_tendsto (hLeft t ht) (hev.mono hm)
  have he : {t : NNReal | 0 < t ∧ X t w ≠ L t w ∧
    ((t:ℝ),X t w - L t w) ∈ ({q : ℝ × ℝ |
      let t := q.1.toNNReal
      let g := G t
      let D := H t - L t w
      let V := x - H t + D
      (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ H t ∧ H t ≤ x ∧ 0 ≤ D ∧
        (x - H t) ∈ Ay ∧ V ∈ Av ∧ 0 < q.2 - V ∧ q.2 - V ∈ Au})}
    = {t : NNReal | B ∧ t = τ} := by
    ext t
    simp only [mem_ofPred_eq, Real.toNNReal_coe]
    rw [show x - H t + (H t - L t w) = x - L t w by ring,
      show X t w - L t w - (x - L t w) = X t w - x by ring]
    constructor
    · rintro ⟨ht,_,htG,hG,_,hhx,_,hy,hv,hu,huA⟩
      have hu' := sub_pos.mp hu
      obtain ⟨hFin,hEq,_⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x ht0 t).2
        ⟨ht,hu',(hf t ht).2.1.mp hhx⟩
      change τ = t at hEq
      exact ⟨⟨hFin,hEq.symm ▸ htG,hEq.symm ▸ hG,hEq.symm ▸ huA,hEq.symm ▸ hv,hEq.symm ▸ hy⟩,hEq.symm⟩
    · rintro ⟨⟨hFin,htG,hG,hu,hv,hy⟩,rfl⟩
      have hu' : x < X τ w := sub_pos.mp (hAu hu)
      obtain ⟨ht,_,hpre⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x ht0 τ).1
        ⟨hFin,rfl,hu'⟩
      obtain ⟨hh,hH,hL⟩ := hf τ ht
      have hHx := hH.mpr hpre
      refine ⟨ht,ne_of_gt ((hL.trans hHx).trans_lt hu'),htG,hG,hh,hHx,
        sub_nonneg.mpr hL,hy,hv,sub_pos.mpr hu',hu⟩
  change _ = if B then (1 : ENNReal) else 0
  rw [he]
  by_cases h : B
  · simp [h]
  · simp [h]

