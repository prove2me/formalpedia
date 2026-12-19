-- Prove2me | solution 1 for GlobalTheory.LambdaValuationPowers.HTCoUniq.smul_lamv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T18:13:08.829757+00:00
-- url     : https://prove2.me/submissions/5688dfb1-0a1c-437e-ab28-1eb9f9c4dde1

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Theorems.hex_d7.hex_8e.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_smul_algebraMap
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_52.hex_f6.Thm_GlobalTheory_LambdaValuationPowers_exists_lamv_eq
import Theorems.hex_0b.hex_55.Thm_PI_IsoDetW_Loc_smul_algebraMap
import Theorems.hex_43.hex_25.Thm_Reformulated_AutPerF_Acris_smul_algebraMap
import Theorems.hex_c0.hex_77.Thm_Reformulated_AutPerF_AinfInv_smul_algebraMap
import Theorems.hex_20.hex_2b.Thm_Reformulated_AutPerF_BcrisPlus_smul_algebraMap
import Theorems.hex_d3.hex_fd.Thm_Reformulated_AutPerF_Bcris_smul_algebraMap
import Theorems.hex_de.hex_c4.Thm_Reformulated_AutPerF_BdRPlus_smul_algebraMap
import Theorems.hex_47.hex_b9.Thm_Reformulated_AutPerF_BdR_smul_algebraMap
import Theorems.hex_a1.hex_70.Thm_Reformulated_AutPerF_Bst_smul_algebraMap
import Theorems.hex_34.hex_49.Thm_Reformulated_AutPerF_CK_smul_algebraMap
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.HTCoUniq
open ReciprocityTheory.Neutral.Cmp
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {A : ValuationSubring Ω} {j : Ω →+* Qbar l}
namespace GlobalTheory.LambdaValuationPowers.HTCoUniq
theorem _root_.solution {m : ℕ} (σ : GK ℚ j) {s : G ℚ Ω} (hs : cycMod ℚ Ω l m s = 1) : σ (lamv l m s) = lamv l m s := by
  obtain ⟨a, -, ha⟩ := exists_lamv_eq hs
  rw [ha, smul_algebraMap]
end GlobalTheory.LambdaValuationPowers.HTCoUniq
