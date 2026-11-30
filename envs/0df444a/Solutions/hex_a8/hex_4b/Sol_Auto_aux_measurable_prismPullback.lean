-- Prove2me | solution 1 for Auto.aux_measurable_prismPullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:57:51.903438+00:00
-- url     : https://prove2.me/submissions/354934e7-6b0b-4630-8291-b3f6f57c36e9

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_fe.hex_82.Thm_Auto_aux_concatVectorEquiv_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n) (h : Fin k → Fin 2)
    (i : Fin (n - k + 1)) :
    Measurable (Function.uncurry
      (fun p : RealVector k × ℝ => aux_prismPullback n k hkn h i p.1 p.2)) := by
  let e := aux_concatVectorEquiv n k hkn
  have hz : Measurable (fun p : (RealVector k × ℝ) × RealVector n => e.symm p.2) :=
    e.symm.measurable.comp measurable_snd
  have ha : Measurable (fun p : (RealVector k × ℝ) × RealVector n => (e.symm p.2).1) :=
    measurable_fst.comp hz
  have ht : Measurable (fun p : (RealVector k × ℝ) × RealVector n => (e.symm p.2).2) :=
    measurable_snd.comp hz
  have hcorner : Measurable (fun p : (RealVector k × ℝ) × RealVector n =>
      cubeCorner ((e.symm p.2).1, (e.symm p.2).1 + p.1.1) h) := by
    unfold cubeCorner
    apply measurable_pi_lambda
    intro j
    split_ifs <;> fun_prop
  have htail : Measurable (fun p : (RealVector k × ℝ) × RealVector n =>
      aux_prismTailMap i p.1.2 (e.symm p.2).1 (e.symm p.2).2) := by
    unfold aux_prismTailMap eraseVector
    apply measurable_pi_lambda
    intro j
    change Measurable (fun p : (RealVector k × ℝ) × RealVector n =>
      aux_prismFiber p.1.2 (e.symm p.2).1 (e.symm p.2).2 (i.succAbove j))
    refine Fin.cases ?_ (fun r => ?_) (i.succAbove j)
    · have hscalar := ((measurable_snd.comp measurable_fst).sub
          ((aux_continuous_coordinateSum k).measurable.comp ha)).sub
            ((aux_continuous_coordinateSum (n - k)).measurable.comp ht)
      change Measurable (fun p : (RealVector k × ℝ) × RealVector n =>
        p.1.2 - coordinateSum (e.symm p.2).1 - coordinateSum (e.symm p.2).2)
      convert hscalar using 1; rfl
    · simpa [aux_prismFiber, Function.comp_def] using (continuous_apply r).measurable.comp ht
  change Measurable (fun p : (RealVector k × ℝ) × RealVector n =>
    concatVector n k hkn
      (cubeCorner ((e.symm p.2).1, (e.symm p.2).1 + p.1.1) h)
      (aux_prismTailMap i p.1.2 (e.symm p.2).1 (e.symm p.2).2))
  have heq : (fun p : (RealVector k × ℝ) × RealVector n =>
      concatVector n k hkn
        (cubeCorner ((e.symm p.2).1, (e.symm p.2).1 + p.1.1) h)
        (aux_prismTailMap i p.1.2 (e.symm p.2).1 (e.symm p.2).2)) =
      fun p : (RealVector k × ℝ) × RealVector n =>
        e (cubeCorner ((e.symm p.2).1, (e.symm p.2).1 + p.1.1) h,
          aux_prismTailMap i p.1.2 (e.symm p.2).1 (e.symm p.2).2) := by
    funext p
    rw [aux_concatVectorEquiv_apply]
  rw [heq]
  exact e.measurable.comp (hcorner.prodMk htail)
end Auto
