-- Prove2me | solution 1 for GlobalTheory.ChowZeroExt.exists_common_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:06:55.192946+00:00
-- url     : https://prove2.me/submissions/2a40f0fa-542a-4bbc-96c6-01a5cf0109dc

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_7c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSolvabilityTransferAlgClosedFieldsStatement
import Definitions.hex_80.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishTransferOfVanishOverAlgebraicClosureStatement
import Definitions.hex_f1.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormZeroSetExtensionFieldIffCommonConeZero
import Theorems.hex_b8.hex_1b.Thm_GlobalTheory_ChowZeroExt_forall_span_iff
import Theorems.hex_c5.hex_85.Thm_GlobalTheory_ChowZeroExt_forall_incIdeal_iff
import Theorems.hex_40.hex_e1.Thm_GlobalTheory_ChowZeroExt_exists_dual
import Theorems.hex_fe.hex_c9.Thm_GlobalTheory_ChowZeroExt_ne_zero_of_dual
import Theorems.hex_42.hex_b7.Thm_GlobalTheory_T_polynomial_solvability_transfer_algClosed_fields
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open MvPolynomial
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.HSChoice
open GlobalTheory GlobalTheory.ChowZeroExt
variable {F : Type} [Field F] {D N d : ℕ} {I : Ideal (MvPolynomial (Fin N) F)}
  {f : MvPolynomial (Fin (D + 1) × Fin N) F}
namespace GlobalTheory.ChowZeroExt
theorem _root_.solution (hf : IsChowForm I D d f) {Ω : Type} [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    (u : Fin (D + 1) × Fin N → Ω) (hu : aeval u f = 0) :
    ∃ y : Fin N → Ω, y ≠ 0 ∧ (∀ g ∈ I, aeval y g = 0) ∧ ∀ i, ∑ j, u (i, j) * y j = 0 := by
  obtain ⟨w, hw⟩ := GlobalTheory.T.polynomial_solvability_transfer_algClosed_fields F _ _ (Ideal.span {f}) (incIdeal (D + 1) I) (fun v hv => by
    obtain ⟨y, hy, h1, h2⟩ := (hf.zero_iff v).1 (hv f (Ideal.subset_span rfl))
    obtain ⟨z, hz⟩ := exists_dual hy
    exact ⟨Sum.elim y z, (forall_incIdeal_iff I _).2 ⟨h1, h2, hz⟩⟩) Ω u
    ((forall_span_iff _ _).2 (by rintro g rfl; exact hu))
  obtain ⟨h1, h2, h3⟩ := (forall_incIdeal_iff I _).1 hw
  exact ⟨_, ne_zero_of_dual h3, h1, h2⟩
end GlobalTheory.ChowZeroExt
