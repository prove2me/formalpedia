-- Prove2me | solution 1 for GlobalTheory.T.jacquet_hom_equiv_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:52.991192+00:00
-- url     : https://prove2.me/submissions/2f696320-7f55-41bc-a67b-ca1e8ce2f96d

import Mathlib
import Definitions.hex_7d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomEquivTransfer
import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_f8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomEquivTransferStatement
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_JacTransport_homLeOne_jacU_of_equiv
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n) (P Q P₁ : Type) [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup P₁] [Module ℂ P₁] (π : Representation ℂ (GL (Fin n) k) P)
    (π' : Representation ℂ (GL (Fin n) k) Q) (σ₁ : Representation ℂ (GL (Fin m) k) P₁) (ξ₁ ξ₂ : kˣ →* ℂˣ),
    Nonempty (π.Equiv π') →
    HomLeOne (jac e π') (twist (leviTgt σ₁ ξ₁ ξ₂) (deltaHalf k fun i : Fin 3 => Fin (blk3 m i))⁻¹) →
    HomLeOne (jacU e π) (leviTgt σ₁ ξ₁ ξ₂) := by
  first | exact @GlobalTheory.JacTransport.homLeOne_jacU_of_equiv | exact GlobalTheory.JacTransport.homLeOne_jacU_of_equiv | (intros; apply GlobalTheory.JacTransport.homLeOne_jacU_of_equiv <;> assumption)
end _root_.GlobalTheory.T
