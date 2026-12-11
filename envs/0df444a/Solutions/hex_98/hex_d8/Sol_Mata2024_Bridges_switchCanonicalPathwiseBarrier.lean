-- Prove2me | solution 1 for Mata2024.Bridges.switchCanonicalPathwiseBarrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:42:00.284164+00:00
-- url     : https://prove2.me/submissions/cdc2f868-a3dd-4cd1-9aec-2e320f63360a

import Theorems.hex_b0.hex_e7.Thm_Mata2024_Bridges_canonicalStitchedBandReflection
import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Theorems.hex_14.hex_d5.Thm_Mata2024_Bridges_switchDriverBoundedVariation
import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_00.hex_d7.Thm_Mata2024_Bridges_switchCadlag
import Theorems.hex_b7.hex_ee.Thm_Mata2024_Bridges_rightContinuousJointEvaluation
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (b : E → ℝ) (hb : Barriers S b) :
    ∀ᵐ ω ∂S.Pmap i,
      let τ (n : ℕ) := (epoch S n ω : ℝ)
      let d (n : ℕ) := τ (n+1)-τ n
      let J (n : ℕ) := S.state n ω
      let W (n : ℕ) := S.driver (n,J n) ω
      let y (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+W n s.toNNReal
      let CL (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Lst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal+W n s.toNNReal)/2+max z 0
      let CR (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < b (J n) then Rst (y n z) (b (J n)) (s.toNNReal : ℝ)
        else (variationOnFromTo (W n) univ 0 s.toNNReal-W n s.toNNReal)/2+max (-z) 0
      let l (n : ℕ) (z : ℝ) := leftLim (CL n z) (d n)
      let r (n : ℕ) (z : ℝ) := leftLim (CR n z) (d n)
      let z : ℕ → ℝ := Nat.rec x (fun n y => y+W n (d n).toNNReal+S.mark (n,J n,J (n+1)) ω-l n y+r n y)
      ∃ L R : StieltjesFunction ℝ, (∀ t < 0, L t = 0) ∧ (∀ t < 0, R t = 0) ∧
        (∀ t ≥ 0, x+S.X t.toNNReal ω-L t+R t ∈ Icc 0 (b (S.H t.toNNReal ω))) ∧
        L.measure {t | 0 ≤ t ∧ x+S.X t.toNNReal ω-L t+R t = b (S.H t.toNNReal ω)}ᶜ = 0 ∧
        R.measure {t | 0 ≤ t ∧ x+S.X t.toNNReal ω-L t+R t = 0}ᶜ = 0 ∧
        L.measure ⟂ₘ R.measure ∧
        ∀ t : ℝ≥0, let n := segmentIndex S t ω
          L (t : ℝ) = (∑ j ∈ Finset.range n,l j (z j)) + CL n (z n) ((t : ℝ)-τ n) ∧
          R (t : ℝ) = (∑ j ∈ Finset.range n,r j (z j)) + CR n (z n) ((t : ℝ)-τ n) := by
  have H := hS
  obtain ⟨_,_,_,_,_,_,hSteps,_,hCad,_,_,_,_⟩ := H
  have hVar :
      ∀ᵐ ω ∂S.Pmap i, ∀ n j, BV (S.single j) → LocallyBoundedVariationOn (S.driver (n,j) ω) univ := by
    refine ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j => ?_))
    by_cases h : BV (S.single j)
    · exact (Mata2024.Bridges.switchDriverBoundedVariation S hS i j n h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ (fun _ hw => (h hw).elim)
  filter_upwards [hVar,hCad i,hSteps i,Mata2024.Bridges.switchCadlag S hS i,
    Mata2024.Bridges.switchEpochBracket S hS i] with ω hV hC hp hx hE
  let τ (n : ℕ) := (epoch S n ω : ℝ)
  let N (t : ℝ) := segmentIndex S t.toNNReal ω
  let X (t : ℝ) := S.X t.toNNReal ω
  let J (n : ℕ) := S.state n ω
  let Y₀ (n : ℕ) := S.driver (n,J n) ω
  let Y (n : ℕ) (t : ℝ) := Y₀ n t.toNNReal
  let mark (n : ℕ) := S.mark (n,J n,J (n+1)) ω
  let widths (n : ℕ) := b (J n)
  let y (n : ℕ) (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+Y n s
  let CL (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < widths n then
      Lst (y n z) (widths n) (s.toNNReal : ℝ)
    else (variationOnFromTo (Y₀ n) univ 0 s.toNNReal+Y n s)/2+max z 0
  let CR (n : ℕ) (z : ℝ) (s : ℝ) := if 0 < widths n then
      Rst (y n z) (widths n) (s.toNNReal : ℝ)
    else (variationOnFromTo (Y₀ n) univ 0 s.toNNReal-Y n s)/2+max (-z) 0
  have hn (t : ℝ) (ht : 0 ≤ t) : τ (N t) ≤ t ∧ t < τ (N t+1) := by
    have H := (hE.2.2.2.2 t.toNNReal (N t)).mp rfl
    have hc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht
    have H₁ : τ (N t) ≤ (t.toNNReal : ℝ) := by exact_mod_cast H.1
    have H₂ : (t.toNNReal : ℝ) < τ (N t+1) := by exact_mod_cast H.2
    exact ⟨H₁.trans_eq hc,hc.symm.trans_lt H₂⟩
  have hτ : StrictMono τ := fun a b hab => by exact_mod_cast hE.1 hab
  have hτ₀ : τ 0 = 0 := by simp [τ,epoch]
  have hNm : Measurable N := by
    apply Monotone.measurable
    intro s t hst
    have hs := (hE.2.2.2.2 s.toNNReal (N s)).mp rfl
    have ht := (hE.2.2.2.2 t.toNNReal (N t)).mp rfl
    by_contra! h
    exact ht.2.not_ge ((hE.1.monotone (Nat.succ_le_iff.mpr h)).trans
      (hs.1.trans (Real.toNNReal_mono hst)))
  have hXm : Measurable X := by
    have H := Mata2024.Bridges.rightContinuousJointEvaluation (fun t (_ : Unit) => S.X t ω)
      (fun t => measurable_const) (fun _ t => (hx t).1)
    exact H.comp (measurable_real_toNNReal.prodMk (measurable_const (a := ())))
  have hDiff (n : ℕ) : (τ (n+1)-τ n).toNNReal = S.hold n ω := by
    have h := Finset.sum_range_succ (fun j => S.hold j ω) n
    change epoch S (n+1) ω = epoch S n ω + S.hold n ω at h
    unfold τ
    rw [h,NNReal.coe_add,add_comm,add_sub_cancel_right,Real.toNNReal_coe]
  have hY (t : ℝ) (ht : 0 ≤ t) :
      X t = (∑ j ∈ Finset.range (N t), (Y j (τ (j+1)-τ j)+mark j))+
        Y (N t) (t-τ (N t)) := by
    have hs : (t-τ (N t)).toNNReal = t.toNNReal - epoch S (N t) ω := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hn t ht).1),
        NNReal.coe_sub ((hE.2.2.2.2 t.toNNReal (N t)).mp rfl).1,Real.coe_toNNReal _ ht]
    rw [show X t = concatenated S t.toNNReal ω from (hp.2.2.2 _).2]
    simp only [concatenated,N,Y,Y₀,J,mark,hDiff,hs]
  have hLoc (n : ℕ) (z : ℝ) : ∃ U V : StieltjesFunction ℝ,
      (∀ s < 0, U s = 0) ∧ (∀ s < 0, V s = 0) ∧
      (∀ s ≥ 0, U s = CL n z s ∧ V s = CR n z s) ∧
      (∀ s ≥ 0, z+Y n s-U s+V s ∈ Icc 0 (widths n)) ∧
      U.measure {s | 0 ≤ s ∧ z+Y n s-U s+V s = widths n}ᶜ = 0 ∧
      V.measure {s | 0 ≤ s ∧ z+Y n s-U s+V s = 0}ᶜ = 0 ∧ U.measure ⟂ₘ V.measure := by
    have hW : 0 < widths n ∨ widths n = 0 ∧ LocallyBoundedVariationOn (Y₀ n) univ := by
      rcases hb (J n) with h | ⟨h,hB⟩
      · exact Or.inl h
      · exact Or.inr ⟨h,hV n (J n) hB⟩
    obtain ⟨U,V,hUn,hVn,hUV,hBand,hUm,hVm,hSing⟩ :=
      Mata2024.Bridges.canonicalLegStieltjesPair (Y₀ n) (hC n (J n)).1
        (hC n (J n)).2 (widths n) z hW
    have hRes (s : ℝ) (hs : 0 ≤ s) : z+Y n s-U s+V s ∈ Icc 0 (widths n) := by
      simpa only [Y,not_lt.mpr hs,if_false] using hBand s
    refine ⟨U,V,hUn,hVn,?_,hRes,?_,?_,hSing⟩
    · intro s hs
      have H := hUV s.toNNReal
      rw [Real.coe_toNNReal _ hs] at H
      exact H
    · refine measure_mono_null ?_ (measure_union_null (Noba2021.Bridges.atomStieltjesBridge U hUn).2 hUm)
      intro s hs
      by_cases hh : 0 ≤ s
      · exact Or.inr (by
          simp only [Set.mem_setOf_eq,not_lt.mpr hh,if_false]
          exact lt_of_le_of_ne (hRes s hh).2 (fun h => hs ⟨hh,h⟩))
      · exact Or.inl (lt_of_not_ge hh)
    · refine measure_mono_null ?_ (measure_union_null (Noba2021.Bridges.atomStieltjesBridge V hVn).2 hVm)
      intro s hs
      by_cases hh : 0 ≤ s
      · exact Or.inr (by
          simp only [Set.mem_setOf_eq,not_lt.mpr hh,if_false]
          exact lt_of_le_of_ne (hRes s hh).1 (fun h => hs ⟨hh,h.symm⟩))
      · exact Or.inl (lt_of_not_ge hh)
  have hState (t : ℝ) : S.H t.toNNReal ω = J (N t) := (hp.2.2.2 _).1
  obtain ⟨L,R,hL,hR,hBand,hLm,hRm,hSing,hRec⟩ :=
    Mata2024.Bridges.canonicalStitchedBandReflection X hXm x τ hτ hτ₀ N hNm hn Y mark widths CL CR hY hLoc
  refine ⟨L,R,hL,hR,?_,?_,hRm,hSing,?_⟩
  · intro t ht
    simpa only [hState,X,widths] using hBand t ht
  · simpa only [hState,X,widths] using hLm
  · intro t
    have H := hRec (t : ℝ) t.coe_nonneg
    simpa only [N,Real.toNNReal_coe] using H
