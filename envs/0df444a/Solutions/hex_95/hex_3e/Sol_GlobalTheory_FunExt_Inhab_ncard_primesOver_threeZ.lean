-- Prove2me | solution 1 for GlobalTheory.FunExt.Inhab.ncard_primesOver_threeZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:24.580933+00:00
-- url     : https://prove2.me/submissions/6d6f2fe0-55ca-4e92-869e-0801708a3557

import Mathlib
import Definitions.hex_f1.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsOrbitProd
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardPrimesOverThreeZ
import Theorems.hex_9a.hex_a6.Thm_GlobalTheory_FunExt_Inhab_finrank_QI
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.CuspRep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FunExt GlobalTheory.FunExt.Inhab
namespace GlobalTheory.FunExt.Inhab
theorem _root_.solution : (threeZ.primesOver (𝓞 QI)).ncard = 1 := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn threeZ (𝓞 QI) (QI ≃ₐ[ℚ] QI)
  have hf := IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd (m := 4) 3 QI (by norm_num)
  have ho : orderOf ((3 : ℕ) : ZMod 4) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hc : Nat.card (QI ≃ₐ[ℚ] QI) = 2 := by rw [IsGalois.card_aut_eq_finrank, finrank_QI]
  rw [show threeZ = Ideal.span {((3 : ℕ) : ℤ)} from rfl, hf, ho, hc, ← mul_assoc] at h
  exact Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_right two_pos (h.trans (one_mul 2).symm))
end GlobalTheory.FunExt.Inhab
