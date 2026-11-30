-- Prove2me | solution 1 for GlobalTheory.Proof.QuotientLengthInfimum.epsQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:32:34.133159+00:00
-- url     : https://prove2.me/submissions/617b8d10-759b-41d5-bd75-28ae5fd348e5

import Mathlib
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SelmerSumLargePrime
import Definitions.hex_4e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TieConclusion
import Theorems.hex_bf.hex_37.Thm_GlobalTheory_Proof_QuotientLengthInfimum_toENNReal_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open scoped ENNReal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.QuotientLengthInfimum
open GlobalTheory.IndefiniteRowSideFullHecke
variable (D : D7) (i : D.nd.Loc)
namespace GlobalTheory.Proof.QuotientLengthInfimum
theorem _root_.solution : BaseSizes.epsQ D i = (SelmerSumLargePrime.twistLen D i : ℝ≥0∞) / (SelmerSumLargePrime.ramLen D i : ℝ≥0∞) := by
  unfold BaseSizes.epsQ SelmerSumLargePrime.twistLen BaseSizes.vO BaseSizes.nlen
  rw [ENat.toENNReal_mul, toENNReal_sum, mul_div_assoc, div_eq_mul_inv (∑ _ ∈ _, _), Finset.sum_mul]
  rfl
end GlobalTheory.Proof.QuotientLengthInfimum
