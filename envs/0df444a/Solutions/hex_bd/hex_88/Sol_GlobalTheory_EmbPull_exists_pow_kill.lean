-- Prove2me | solution 1 for GlobalTheory.EmbPull.exists_pow_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:51:18.390475+00:00
-- url     : https://prove2.me/submissions/26bef9f3-4a38-4e3b-8a9c-ceaeee19d5cb

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Theorems.hex_0e.hex_5d.Thm_GlobalTheory_EmbPull_gs_pullTo
import Theorems.hex_11.hex_65.Thm_GlobalTheory_EmbPull_mem_wchart_of_eq
import Theorems.hex_3a.hex_84.Thm_GlobalTheory_AbLaw_SecOn_exists_pow_smul_eq_zero
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
import Theorems.hex_19.hex_22.Thm_GlobalTheory_PushInv_stalk_inj
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_QCoh_exists_pow_smul_eq_zero
import Theorems.hex_91.hex_95.Thm_GlobalTheory_SegreCoord_gs_stalkMap
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EmbPull
open ReciprocityTheory.ChartRestriction.G.Out VVRank TopologicalSpace
variable {X Y Y' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
namespace GlobalTheory.EmbPull
theorem _root_.solution [CompactSpace Y] (hL : L.IsLB) {φ : K → (Y ⟶ X)}
    {φ' : K → (Y' ⟶ X)} {ε : K → ℤ} (h : Y' ⟶ Y) [IsOpenImmersion h] (e : ∀ k, h ≫ φ k = φ' k) (a : Γ(Y, ⊤))
    (ha : h.opensRange = Y.basicOpen a) (u : (LB.LinComb L φ ε).Sec) (hu : ∀ j, (pullTo u h e).f j = 0) :
    ∃ n : ℕ, ∀ j, resG Y le_top (a ^ n) * u.f j = 0 := by
  obtain ⟨n, hn⟩ := AbLaw.SecOn.exists_pow_smul_eq_zero (LB.isLB_linComb hL φ ε) (V := ⊤) isCompact_univ a le_top rfl
    ((AbLaw.SecOn.topEquiv _).symm u) (GlobalTheory.LB.sec_ext fun j => fn_ext fun y hy => by
      obtain ⟨z, rfl⟩ := ha.ge hy.1
      have hj := mem_wchart_of_eq h e z j hy.2
      have q := (gs_pullTo u h e (𝟙 _) z j hj).symm.trans ((congrArg (gs _ z _) (hu j)).trans (LBGerm.gs_zero _ z _ hj))
      rw [Category.id_comp] at q
      replace q := (gs_stalkMap h z (LB.wchart L φ j) hy.2 _).symm.trans q
      have hy' : (𝟙 Y : Y ⟶ Y) (h z) ∈ ⊤ ⊓ (LB.LinComb L φ ε).U j := ⟨trivial, hy.2⟩
      refine (gs_res (𝟙 Y) (h z) (inf_le_inf_right _ le_top) hy _).trans ((gs_res (𝟙 Y) (h z) inf_le_right hy' (u.f j)).trans
        (Eq.trans ?_ (LBGerm.gs_zero (𝟙 Y) (h z) _ hy).symm))
      exact PushInv.stalk_inj h z (q.trans (map_zero _).symm))
  have := congrArg (AbLaw.SecOn.topEquiv _) hn
  rw [map_smul, LinearEquiv.apply_symm_apply, map_zero] at this
  exact ⟨n, fun j => congrArg (fun q => q.f j) this⟩
end GlobalTheory.EmbPull
