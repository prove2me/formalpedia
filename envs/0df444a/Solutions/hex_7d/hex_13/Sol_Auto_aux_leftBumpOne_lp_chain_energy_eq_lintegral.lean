-- Prove2me | solution 1 for Auto.aux_leftBumpOne_lp_chain_energy_eq_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:08.154129+00:00
-- url     : https://prove2.me/submissions/282d979b-11cf-44fe-ac4e-137462199372

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_57.hex_8e.Thm_Auto_aux_leftBumpOne_averageLp_enorm_sub
public import Theorems.hex_03.hex_3c.Thm_Auto_aux_twistedAverage_memLp


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi : SchwartzMap ℝ ℝ) (f : ReductionNormalizedTuple n) (J : ℕ) (k : ℤ)
    (u : Fin (J + 1) → aux_dyadicInterval k) (_hu : Monotone u) :
    (∑ j : Fin J,
      ‖aux_leftBumpOne_averageLp hn phi f (u j.succ) -
        aux_leftBumpOne_averageLp hn phi f (u j.castSucc)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ x,
        ∑ j : Fin J,
          ‖twistedAverageAtScale (u j.succ) (fun q ↦ phi q) (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale (u j.castSucc) (fun q ↦ phi q)
              (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ) := by
  let g : Fin J → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦
    twistedAverageAtScale (u j.succ) (fun q ↦ phi q) (fun i y ↦ f.1 i y) x -
      twistedAverageAtScale (u j.castSucc) (fun q ↦ phi q) (fun i y ↦ f.1 i y) x
  have hmem (j : Fin J) : MemLp (g j) 2 volume := by
    let hs := aux_twistedAverage_memLp hn f.1 (aux_leftBumpOne_scaleKernel phi (u j.succ))
      (aux_leftBumpOne_scaleKernel_memLp phi (u j.succ))
    let ht := aux_twistedAverage_memLp hn f.1 (aux_leftBumpOne_scaleKernel phi (u j.castSucc))
      (aux_leftBumpOne_scaleKernel_memLp phi (u j.castSucc))
    change MemLp
      (twistedAverage (aux_leftBumpOne_scaleKernel phi (u j.succ)) (fun i y ↦ f.1 i y) -
        twistedAverage (aux_leftBumpOne_scaleKernel phi (u j.castSucc))
          (fun i y ↦ f.1 i y)) 2 volume
    exact hs.sub ht
  have hmeas (j : Fin J) : AEMeasurable (fun x ↦ ‖g j x‖ₑ ^ (2 : ℝ)) volume :=
    (hmem j).aestronglyMeasurable.enorm.pow_const _
  calc
    (∑ j : Fin J,
      ‖aux_leftBumpOne_averageLp hn phi f (u j.succ) -
        aux_leftBumpOne_averageLp hn phi f (u j.castSucc)‖ₑ ^ (2 : ℝ)) =
        ∑ j : Fin J, eLpNorm (g j) 2 volume ^ (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ))
        (aux_leftBumpOne_averageLp_enorm_sub hn phi f (u j.succ) (u j.castSucc))
    _ = ∑ j : Fin J, ∫⁻ x, ‖g j x‖ₑ ^ (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      exact eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := g j)
        (p := (2 : NNReal)) (by norm_num)
    _ = ∫⁻ x, ∑ j : Fin J, ‖g j x‖ₑ ^ (2 : ℝ) := by
      simpa using (lintegral_finsetSum' (μ := volume) Finset.univ
        (f := fun j x ↦ ‖g j x‖ₑ ^ (2 : ℝ)) (fun j _ ↦ hmeas j)).symm
end Auto
