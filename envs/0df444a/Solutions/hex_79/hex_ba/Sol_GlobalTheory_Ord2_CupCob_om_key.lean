-- Prove2me | solution 1 for GlobalTheory.Ord2.CupCob.om_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T14:43:27.639666+00:00
-- url     : https://prove2.me/submissions/82baa87f-9dce-4828-8418-07cb3cac6bba

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralPadicInt
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Theorems.hex_f5.hex_3b.Thm_GlobalTheory_Ord2_CupCob_det_sq
import Theorems.hex_21.hex_16.Thm_GlobalTheory_Ord2_CupCob_mat_dual1
import Theorems.hex_da.hex_ef.Thm_GlobalTheory_Ord2_CupCob_om_smul_right
import Theorems.hex_f8.hex_e2.Thm_GlobalTheory_Ord2_CupCob_om_mulVec
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.CupCob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.CupCob
theorem _root_.solution (W : R2 Ω l) (h : dt W ^ 2 = 1) (s : G ℚ Ω) (p q : Fin 2 → Qbar l) :
    om (mat W s *ᵥ p) (mat (dual1 W) s *ᵥ q) = eps l s * om p q := by
  rw [mat_dual1 W h, Matrix.smul_mulVec, om_smul_right, om_mulVec]
  linear_combination (eps l s * om p q) * det_sq W h s
end GlobalTheory.Ord2.CupCob
