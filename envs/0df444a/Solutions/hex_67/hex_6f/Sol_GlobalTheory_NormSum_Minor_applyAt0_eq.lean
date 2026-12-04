-- Prove2me | solution 1 for GlobalTheory.NormSum.Minor.applyAt0_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:12:15.446912+00:00
-- url     : https://prove2.me/submissions/62494aad-ad52-490c-bdff-e317dba3a43a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Minor
open ReciprocityTheory.ChartRestriction.G Matrix
variable {D : D7} {a d : ℕ}
namespace GlobalTheory.NormSum.Minor
theorem _root_.solution (P : MvPolynomial (GL3Theta.Idx D a d) ℂ) (G : VC D a d → ℂ) :
    GL3Theta.applyAt0 D P G = I2.polyDeriv P (coordV D) G 0 := by
  unfold GL3Theta.applyAt0 I2.polyDeriv taylor
  refine Finset.sum_congr rfl fun α _ => ?_
  have h : (α.prod fun _ n => (n.factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [mul_assoc, mul_div_cancel₀ _ h]
  rfl
end GlobalTheory.NormSum.Minor
