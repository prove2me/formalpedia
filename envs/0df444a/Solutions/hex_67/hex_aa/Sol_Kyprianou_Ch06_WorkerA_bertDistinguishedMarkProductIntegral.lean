-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertDistinguishedMarkProductIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:12:49.66583+00:00
-- url     : https://prove2.me/submissions/0646f1cb-7d60-4538-ae76-c5602b31634b

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Separate a distinguished iid mark and integrate the remaining product. -/
theorem solution (F : Measure Real) [IsProbabilityMeasure F]
    (n : Nat) (i : Fin (n+1)) (H : Real → ENNReal)
    (g : Real → Real → ENNReal) (hH : Measurable H)
    (hg : Measurable (Function.uncurry g)) :
    (∫⁻ z : Fin (n+1) → Real,
      H (z i) * ∏ j : Fin n, g (z i) (z (i.succAbove j))
        ∂Measure.pi (fun _ => F)) =
      ∫⁻ x, H x * (∫⁻ y, g x y ∂F)^n ∂F := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Real) i
  let G (p : Real × (Fin n → Real)) :=
    H p.1 * ∏ j : Fin n, g p.1 (p.2 j)
  have hgx (x : Real) : Measurable (g x) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable G := by
    apply (hH.comp measurable_fst).mul
    apply Finset.measurable_prod
    intro j _
    exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => F) i
  change (∫⁻ z, G (e z) ∂Measure.pi (fun _ : Fin (n+1) => F)) = _
  rw [he.lintegral_comp hG,lintegral_prod _ hG.aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ z : Fin n → Real, H x * ∏ j : Fin n, g x (z j)
    ∂Measure.pi (fun _ => F)) = _
  have hm : Measurable (fun z : Fin n → Real => ∏ j : Fin n, g x (z j)) := by
    exact Finset.measurable_prod _ (fun j _ => (hgx x).comp (measurable_pi_apply j))
  rw [lintegral_const_mul _ hm]
  congr 1
  have hi : iIndepFun (fun j : Fin n => fun z : Fin n → Real => g x (z j))
      (Measure.pi (fun _ => F)) :=
    iIndepFun_pi (fun _ => (hgx x).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun j => (hgx x).comp (measurable_pi_apply j))]
  have hterm (j : Fin n) : (∫⁻ z : Fin n → Real, g x (z j)
    ∂Measure.pi (fun _ => F)) = ∫⁻ y, g x y ∂F :=
      (measurePreserving_eval (fun _ : Fin n => F) j).lintegral_comp (hgx x)
  simp_rw [hterm]
  simp
