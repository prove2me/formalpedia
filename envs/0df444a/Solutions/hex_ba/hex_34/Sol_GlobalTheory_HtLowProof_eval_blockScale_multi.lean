-- Prove2me | solution 1 for GlobalTheory.HtLowProof.eval_blockScale_multi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:01:28.247121+00:00
-- url     : https://prove2.me/submissions/f3c0f693-d849-467d-a4d8-a467af5bdeb5

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
import Definitions.hex_28.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffLeOfBounded
import Definitions.hex_0b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFrameNormEqZero
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogEvalSubLeBlockSphereMeanMultidegreeStatement
import Definitions.hex_94.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiformHeightLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
open GlobalTheory GlobalTheory.HtLowProof
namespace GlobalTheory.HtLowProof
theorem _root_.solution {B N : ℕ} {a : Fin B → ℕ} {h : MvPolynomial (Fin B × Fin N) ℂ}
    (hh : IsMultiHomogeneous a h) (r : Fin B → ℂ) (v : Fin B × Fin N → ℂ) :
    eval (fun q => r q.1 * v q) h = (∏ i, r i ^ a i) * eval v h := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hr : ∏ q : Fin B × Fin N, r q.1 ^ s q = ∏ i, r i ^ a i := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    show ∏ y, r i ^ s (i, y) = _
    rw [Finset.prod_pow_eq_pow_sum, hh s hs i]
  simp_rw [mul_pow, Finset.prod_mul_distrib, hr]
  ring
end GlobalTheory.HtLowProof
