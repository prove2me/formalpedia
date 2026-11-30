-- Prove2me | solution 1 for Auto.aux_shortLong_tBump_auxHyp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:24.278517+00:00
-- url     : https://prove2.me/submissions/534854d5-62e5-4839-94fb-e07e02318772

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_f2.hex_01.Thm_Auto_aux_shortLong_T_eq_tBump

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi : SchwartzMap ℝ ℝ)
    (hTphi : aux_mainAuxiliaryFourierHypotheses
      (Auto.aux_T (fun x : ℝ ↦ phi x))) :
    ∃ tau : SchwartzMap ℝ ℝ, (tau : ℝ → ℝ) = aux_tBump phi ∧
      aux_mainAuxiliaryHypotheses tau := by
  let psi : SchwartzMap ℝ ℝ :=
    SchwartzMap.smulLeftCLM ℝ (fun u : ℝ ↦ u) phi
  let tau : SchwartzMap ℝ ℝ := SchwartzMap.derivCLM ℝ ℝ psi
  have htau : (tau : ℝ → ℝ) = aux_tBump phi := by
    funext u
    change SchwartzMap.derivCLM ℝ ℝ psi u = aux_tBump phi u
    simp only [SchwartzMap.derivCLM_apply, aux_tBump]
    congr 1
    funext z
    rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
    simp only [smul_eq_mul]
  refine ⟨tau, htau, ?_⟩
  · unfold aux_mainAuxiliaryHypotheses
    rw [show (fun x : ℝ ↦ tau x) =
      Auto.aux_T (fun x : ℝ ↦ phi x) by
        exact htau.trans (aux_shortLong_T_eq_tBump phi).symm]
    exact hTphi
end Auto
