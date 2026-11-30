-- Prove2me | solution 1 for QnYLeibnizW.hasDerivAt_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:18:55.765307+00:00
-- url     : https://prove2.me/submissions/11a9846d-269f-47b7-bc07-9e9b635aee71

import Definitions.hex_3f.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateTransposeLeibniz_ExpMulVecFix
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_2b.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateTransposeLeibniz_YOperatorLeibnizRule
import Theorems.hex_86.hex_8c.Thm_QnYLeibnizW_curve_zero
import Theorems.hex_64.hex_8e.Thm_Formalism_REAL_hasDerivAt_matrix_exp_smul_at_zero
import Theorems.hex_92.hex_b7.Thm_QnYLeibnizW_exp_mem_glev
import Theorems.hex_30.hex_7f.Thm_QnYLeibnizW_glev_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
namespace QnYLeibnizW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Gen
variable {n : ℕ}
end Gen
section Pos
variable {k r : ℕ} {i : Fin (r + 1)}
end Pos
section Deriv
variable {k r : ℕ} {i : Fin (r + 1)}
private theorem hasDerivAt_mul_exp_smul_zero' {n : ℕ} (g X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X)) (g * X) 0 := by
  let large₂ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => g * M
      map_add' := fun M N => Matrix.mul_add g M N
      map_smul' := fun c M => by simp [Matrix.mul_smul] }
  have h := large₂.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_matrix_exp_smul_at_zero X)
  exact h
end Deriv
end QnYLeibnizW
end
end

set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open QnYLeibnizW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {i : Fin (r + 1)}
namespace QnYLeibnizW
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f F : Mx k r → E) (U : Set (Mx k r)) (g X : Mx k r) (hU : IsOpen U) (hgU : g ∈ U)
    (hg : g ∈ Glev k r i) (hF : ContDiffOn ℝ ∞ F U) (hfF : ∀ h ∈ U, h ∈ Glev k r i → f h = F h)
    (hX : inLieLev k r i X) :
    HasDerivAt (fun t : ℝ => f (g * NormedSpace.exp ((t : ℂ) • X))) (fderiv ℝ F g (g * X)) 0 := by
  have hc : HasDerivAt (fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X)) (g * X) 0 := hasDerivAt_mul_exp_smul_zero' g X
  have hFd : DifferentiableAt ℝ F g :=
    (hF.contDiffAt (hU.mem_nhds hgU)).differentiableAt (by first | simp | exact_mod_cast le_top)
  have h1 := hFd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (curve_zero g X).symm
  apply h1.congr_of_eventuallyEq
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), g * NormedSpace.exp ((t : ℂ) • X) ∈ U := by
    have hmem : U ∈ 𝓝 (g * NormedSpace.exp (((0 : ℝ) : ℂ) • X)) := by
      rw [curve_zero]
      exact hU.mem_nhds hgU
    exact hc.continuousAt.preimage_mem_nhds hmem
  filter_upwards [hev] with t ht
  exact hfF _ ht (glev_mul hg (exp_mem_glev hX t))
end QnYLeibnizW
