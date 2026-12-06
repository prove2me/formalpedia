-- Prove2me | solution 2 for PositivityTheory.ThK.PT.loc_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:48:08.523345+00:00
-- url     : https://prove2.me/submissions/71ab4e8a-c4ca-4745-a150-5388bf099076

import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Theorems.hex_cd.hex_fe.Thm_PositivityTheory_ThK_PT_locChar_eq
import Theorems.hex_6e.hex_ad.Thm_PositivityTheory_ThK_PT_loc_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a5.hex_02.Thm_GlobalTheory_LFun_isUnram_iff
import Theorems.hex_00.hex_72.Thm_GlobalTheory_LFun_isUnram_of_isInertAt
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_LFun_valued_complMap
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Neutral.B1 (localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
namespace PositivityTheory.ThK.PT
theorem _root_.solution (hw : IsInertAt F E v w) {χ : Chr F E} (hu : UnrAt χ w)
    (h1 : ∀ a, χ (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) a) = 1) {χv : (Ev E v)ˣ →* Circle}
    (H : IsLocChar χ v χv) : χv = 1 := MonoidHom.ext fun y => by
  have h := (under_eq_iff hw w).2 rfl
  have h0 : Valued.v (toCompl h y) ≠ 0 := (Valuation.ne_zero_iff _).2 (y.isUnit.map (toCompl h)).ne_zero
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective F (Valued.v (toCompl h y))
  have hx0 : x ≠ 0 := (Valuation.ne_zero_iff _).1 (hx ▸ h0)
  set s := Units.map (algebraMap (Fv F v) (Ev E v) : Fv F v →* Ev E v) (Units.mk0 x hx0) with hs
  have e1 : χv s = 1 := (loc_algebraMap H _).trans (h1 _)
  have e2 : Valued.v (toCompl h s) = Valued.v (toCompl h y) := by
    change Valued.v (toCompl h (x ⊗ₜ[F] 1)) = _
    rw [toCompl_tmul, map_one, mul_one, valued_complMap h hx0, isUnram_iff.1 (isUnram_of_isInertAt hw) w h, pow_one, hx]
  have e3 := hu (Units.map (toCompl h).toMonoidHom (y / s)) (by
    unfold Formalism.L2.Host.IsUnitAt
    rw [map_div, Units.val_div_eq_div_val, map_div₀]
    exact (div_eq_one_iff_eq (e2 ▸ h0)).2 e2.symm)
  have e4 : χv (y / s) = 1 := by
    rw [locChar_eq hw h H]
    exact Circle.ext (congrArg Units.val e3)
  rwa [map_div, e1, div_one] at e4
end PositivityTheory.ThK.PT
