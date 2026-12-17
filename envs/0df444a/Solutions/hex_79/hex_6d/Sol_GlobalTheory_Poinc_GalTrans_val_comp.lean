-- Prove2me | solution 1 for GlobalTheory.Poinc.GalTrans.val_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:29:23.485605+00:00
-- url     : https://prove2.me/submissions/cab522c2-e7ab-430c-bf2b-fc617d7dc426

import Mathlib
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLab
import Definitions.hex_d2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHomExtensionOfIsOpenImmersion
import Definitions.hex_7d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfGenericNormalLocalBase
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_1d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonFibre
import Theorems.hex_1e.hex_08.Thm_GlobalTheory_Poinc_GalTrans_valF_app
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_60.hex_11.Thm_GlobalTheory_FlagTan_IsDef_val_eq
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_FormalValue_HasCoords_val_eq
import Theorems.hex_ae.hex_62.Thm_GlobalTheory_HolHom_valR_comp
import Theorems.hex_27.hex_82.Thm_GlobalTheory_OneBasis_ShortSum_val_eq
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_val_eq
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_SS_Translates_val_eq
import Theorems.hex_17.hex_68.Thm_GlobalTheory_ZH_EvCrd_valR_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_56.hex_97.Thm_GlobalTheory_ZH_RatModel_IsHom_valF_app
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.GalTrans
open GlobalTheory.CechPic
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {φ : Ω →+* Ω} {s : M.Z ⟶ M.Z}
namespace GlobalTheory.Poinc.GalTrans
theorem _root_.solution (hs : M.pt ≫ s = spMap φ ≫ M.pt) {K : Type} [Field K] (y : Sp K ⟶ M.Z) (w : Sp K) {x : Ω}
    (hx : x ∈ M.O (s (y w))) : M.val (y ≫ s) x = M.val y (φ x) := by
  obtain ⟨U, a, hz, rfl⟩ := hx
  have h1 : Set.range y ⊆ (s ⁻¹ᵁ U : M.Z.Opens) := by
    rw [RatModel.range_eq_singleton y w, Set.singleton_subset_iff]
    exact hz
  rw [RatModel.val_eq h1 (valF_app hs ⟨_, hz⟩ a),
    RatModel.val_valF (U := U) (by rintro _ ⟨w', rfl⟩; exact h1 ⟨w', rfl⟩)]
  exact GlobalTheory.Points.valR_comp y s U a
end GlobalTheory.Poinc.GalTrans
