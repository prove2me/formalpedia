-- Prove2me | solution 1 for GlobalTheory.HolDict.ShortVec.exists_common_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:18:55.985686+00:00
-- url     : https://prove2.me/submissions/c93fa732-55bd-473d-abd4-2e36d9fd58e8

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open scoped TensorProduct
variable {F E A : Type} [Field F] [Field E] [Algebra F E] [CommRing A] [Algebra F A] {m : ℕ}
namespace GlobalTheory.HolDict.ShortVec
theorem _root_.solution {ι : Type} [Fintype ι] (R : Subring A) (x : ι → A)
    (h : ∀ i, ∃ d : ℕ, 0 < d ∧ (d : A) * x i ∈ R) : ∃ d : ℕ, 0 < d ∧ ∀ i, (d : A) * x i ∈ R := by
  classical
  choose n h0 h1 using h
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ => h0 i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.cast_mul, mul_assoc]
  exact R.mul_mem (natCast_mem R _) (h1 i)
end GlobalTheory.HolDict.ShortVec
