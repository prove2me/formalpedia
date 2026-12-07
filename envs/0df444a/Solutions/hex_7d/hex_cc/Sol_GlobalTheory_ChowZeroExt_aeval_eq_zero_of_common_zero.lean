-- Prove2me | solution 1 for GlobalTheory.ChowZeroExt.aeval_eq_zero_of_common_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:06:53.41638+00:00
-- url     : https://prove2.me/submissions/b584361b-dc80-45f3-b81d-b0a1112a9bea

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_7c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSolvabilityTransferAlgClosedFieldsStatement
import Definitions.hex_80.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishTransferOfVanishOverAlgebraicClosureStatement
import Definitions.hex_f1.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormZeroSetExtensionFieldIffCommonConeZero
import Theorems.hex_c5.hex_85.Thm_GlobalTheory_ChowZeroExt_forall_incIdeal_iff
import Theorems.hex_40.hex_e1.Thm_GlobalTheory_ChowZeroExt_exists_dual
import Theorems.hex_fe.hex_c9.Thm_GlobalTheory_ChowZeroExt_ne_zero_of_dual
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_86.hex_1a.Thm_GlobalTheory_T_vanish_transfer_of_vanish_over_algebraicClosure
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
theorem _root_.solution (hf : IsChowForm I D d f) {Ω : Type} [Field Ω] [Algebra F Ω]
    (u : Fin (D + 1) × Fin N → Ω) (y : Fin N → Ω) (hy : y ≠ 0) (hI : ∀ g ∈ I, aeval y g = 0)
    (hu : ∀ i, ∑ j, u (i, j) * y j = 0) : aeval u f = 0 := by
  obtain ⟨z, hz⟩ := exists_dual hy
  have key := GlobalTheory.T.vanish_transfer_of_vanish_over_algebraicClosure F _ (incIdeal (D + 1) I) (rename Sum.inl f) (fun x hx => by
    obtain ⟨h1, h2, h3⟩ := (forall_incIdeal_iff I x).1 hx
    rw [aeval_rename]
    exact (hf.zero_iff _).2 ⟨_, ne_zero_of_dual h3, h1, h2⟩) Ω (Sum.elim u (Sum.elim y z))
    ((forall_incIdeal_iff I _).2 ⟨hI, hu, hz⟩)
  rwa [aeval_rename] at key
end GlobalTheory.ChowZeroExt
