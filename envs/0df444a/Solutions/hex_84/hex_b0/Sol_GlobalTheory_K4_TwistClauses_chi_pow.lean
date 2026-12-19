-- Prove2me | solution 1 for GlobalTheory.K4.TwistClauses.chi_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T19:03:27.948297+00:00
-- url     : https://prove2.me/submissions/e28ac446-0657-4104-90da-ac2f783ed4b5

import Mathlib
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftSLMapMulInvMem
import Definitions.hex_f9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUse
import Definitions.hex_de.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormEqOneOfIsUnitToZModPow
import Theorems.hex_0c.hex_92.Thm_GlobalTheory_K4_TwistClauses_cycRes_ne_zero
import Theorems.hex_af.hex_73.Thm_GlobalTheory_K4_TwistClauses_chi_eq_one
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_4c.hex_49.Thm_GlobalTheory_MemLoc_TateTwist_chi_eq_one
import Theorems.hex_c1.hex_0c.Thm_GlobalTheory_RealIndexBound_chi_eq_one
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_cd.hex_93.Thm_WlocSk_HM_Grp_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.KA
open scoped Matrix MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TwistClauses
variable {l : ℕ} [hl : Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
variable {ψ : ZMod l → Qbar l} {χ : G ℚ Ω →* (Qbar l)ˣ}
namespace GlobalTheory.K4.TwistClauses
theorem _root_.solution (hχ : ∀ s, (χ s : Qbar l) = ψ (cycRes l Ω s)) (s : G ℚ Ω) : (χ s : Qbar l) ^ (l - 1) = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow,
    chi_eq_one hχ (by rw [map_pow]; exact ZMod.pow_card_sub_one_eq_one (cycRes_ne_zero s)), Units.val_one]
end GlobalTheory.K4.TwistClauses
