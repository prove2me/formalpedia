-- Prove2me | solution 1 for GlobalTheory.HolDict.ShortVec.exists_denom_dot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:40.492481+00:00
-- url     : https://prove2.me/submissions/834f4a55-c1f2-49e2-b8e6-9a11ed8c6614

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Theorems.hex_5d.hex_79.Thm_GlobalTheory_HolDict_ShortVec_exists_common_denom
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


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
theorem _root_.solution (b : Module.Basis (Fin m) F E) (R : Subring A)
    (hR : ∀ a : A, ∃ d : ℕ, 0 < d ∧ (d : A) * a ∈ R) {n : ℕ} (w : Fin n → A ⊗[F] E) :
    ∃ d : ℕ, 0 < d ∧ ∀ (y : Fin n → A ⊗[F] E) (e : ℕ),
      (∀ j k, (e : A) * (Algebra.TensorProduct.basis A b).repr (y j) k ∈ R) →
      ∀ l, ((d * e : ℕ) : A) * (Algebra.TensorProduct.basis A b).repr (∑ j, y j * w j) l ∈ R := by
  set B := Algebra.TensorProduct.basis A b
  obtain ⟨d, hd, h⟩ := exists_common_denom R
    (fun p : Fin n × Fin m × Fin m => B.repr (B p.2.1 * w p.1) p.2.2) fun _ => hR _
  refine ⟨d, hd, fun y e hy l => ?_⟩
  rw [map_sum, Finsupp.finset_sum_apply, Finset.mul_sum]
  refine R.sum_mem fun j _ => ?_
  rw [← B.sum_repr (y j), Finset.sum_mul, map_sum, Finsupp.finset_sum_apply, Finset.mul_sum]
  refine R.sum_mem fun k _ => ?_
  rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, mul_comm (d : A), mul_mul_mul_comm]
  exact R.mul_mem (hy j k) (h (j, k, l))
end GlobalTheory.HolDict.ShortVec
