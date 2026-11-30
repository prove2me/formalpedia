-- Prove2me | solution 1 for Kyprianou.Ch06.unitEntranceDiscountImpliesRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:20:59.60943+00:00
-- url     : https://prove2.me/submissions/e1161be9-da28-4863-92cf-806a180d76eb

import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- Unit discounted entrance expectation entails immediate entrance almost surely. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (h : (∫ w, let t := firstEntranceTime X 0 (Ioi (0:ℝ)) w
      if t = ⊤ then (0:ℝ) else Real.exp (-(((t.untopD 0 : NNReal):ℝ))) ∂P) = 1) :
    (∀ᵐ w ∂P, firstEntranceTime X 0 (Ioi (0:ℝ)) w = 0) ∧
      IsRegularFor P X 0 (Ici 0) := by
  let tau := firstEntranceTime X 0 (Ioi (0:ℝ))
  let f (w : Omega) := if tau w = ⊤ then (0:ℝ) else
      Real.exp (-(((tau w).untopD 0 : NNReal):ℝ))
  have ht := strictUpperEntranceAEMeasurable P X hX 0
  let tm := ht.mk tau
  have hm : Measurable (fun w : Omega => if tm w = ⊤ then (0:ℝ) else
      Real.exp (-(((tm w).untopD 0 : NNReal):ℝ))) :=
    Measurable.ite (ht.measurable_mk (measurableSet_singleton ⊤)) measurable_const
      ((NNReal.continuous_coe.measurable.comp (ht.measurable_mk.untopD 0)).neg.exp)
  have hfm : AEMeasurable f P := by
    refine hm.aemeasurable.congr ?_
    filter_upwards [ht.ae_eq_mk] with w hw
    change tau w = tm w at hw
    simp only [f,← hw]
  have hfbd (w : Omega) : 0 ≤ f w ∧ f w ≤ 1 := by
    dsimp only [f]
    split_ifs
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))⟩
  have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hfbd w).1]; exact (hfbd w).2)
  have hi : (∫ w, 1 - f w ∂P) = 0 := by
    rw [integral_sub (integrable_const 1) hfi,integral_const]
    simpa [f,tau] using sub_eq_zero.mpr h.symm
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun w => sub_nonneg.mpr (hfbd w).2)
    ((integrable_const 1).sub hfi)).mp hi
  have heq : ∀ᵐ w ∂P, tau w = 0 := by
    filter_upwards [hz] with w hw
    change 1 - f w = 0 at hw
    have hh : f w = 1 := by linarith
    by_cases htop : tau w = ⊤
    · simp [f,htop] at hh
    · have he : Real.exp (-(((tau w).untopD 0 : NNReal):ℝ)) = Real.exp 0 := by
        simpa [f,htop] using hh
      have hv : ((tau w).untopD 0 : NNReal) = 0 := by
        have he' := Real.exp_injective he
        exact_mod_cast (neg_eq_zero.mp he')
      cases htau : tau w with
      | top => exact (htop htau).elim
      | coe t =>
        rw [htau] at hv
        change t = 0 at hv
        simp [hv]
  refine ⟨heq,?_⟩
  have hsub (w : Omega) : firstEntranceTime X 0 (Ici (0:ℝ)) w ≤ tau w := by
    unfold firstEntranceTime tau
    apply sInf_le_sInf
    apply image_mono
    intro t ht
    exact ⟨ht.1,le_of_lt (show 0 < 0 + X t w from ht.2)⟩
  have hclosed : ∀ᵐ w ∂P, firstEntranceTime X 0 (Ici (0:ℝ)) w = 0 := by
    filter_upwards [heq] with w hw
    exact le_antisymm ((hsub w).trans_eq hw) zero_le
  unfold IsRegularFor
  have hn : P {w | ¬ firstEntranceTime X 0 (Ici (0:ℝ)) w = 0} = 0 := ae_iff.mp hclosed
  exact (measure_of_measure_compl_eq_zero (s := {w | firstEntranceTime X 0 (Ici (0:ℝ)) w = 0}) hn).trans measure_univ
