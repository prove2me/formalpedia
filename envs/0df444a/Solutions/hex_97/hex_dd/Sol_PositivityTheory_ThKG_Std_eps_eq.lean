-- Prove2me | solution 1 for PositivityTheory.ThKG.Std.eps_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:19:16.234897+00:00
-- url     : https://prove2.me/submissions/171005c9-d815-4835-9254-4a372749de84

import Definitions.hex_bf.hex_33.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ConeVal
import Definitions.hex_81.hex_2b.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_SmallFSing
import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_57.hex_15.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitCharacterFacts
import Definitions.hex_26.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ResCardAndUniformizer
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_89.hex_a4.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ExistsVol
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_91.hex_c0.Thm_GlobalTheory_CompanionTheory_IdxAd_Unif_resCard_and_uniformizer
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_a9.hex_93.Thm_GlobalTheory_Orb_exists_isUnif
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ec.hex_49.Thm_GlobalTheory_SplitFlip_exists_isUnif
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_84.hex_5d.Thm_PositivityTheory_ThKF_Std_congr
import Theorems.hex_e6.hex_97.Thm_PositivityTheory_ThKG_Std_gI_gauss
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK.SplitDict PositivityTheory.ThKG.StdDict PositivityTheory.ThKG.Loc MeasureTheory ValuativeRel Topology GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}
open PositivityTheory.ThK.SplitLoc
attribute [local instance] PositivityTheory.ThKG.Std.measFv
attribute [local instance] PositivityTheory.ThKG.Std.borelFv
attribute [local instance] PositivityTheory.ThKG.Std.scFv
variable {B : Base F E}
namespace PositivityTheory.ThKG.Std
theorem _root_.solution {m : Measure (Fv F v)} (hm : IsVol m) {ψ : AddChar (AF F) ℂ} (hψ : IsPsi (psiV ψ v)) {ν : (Fv F v)ˣ →* ℂˣ} {κ : ℕ}
    (h : condExp ν = κ + 1) (hν : CondLE (unifAt v) (κ + 1) ν) (z : ℕ) :
    gI m (psiV ψ v) ν (((unifAt v : Fv F v) ^ (κ + 1))⁻¹) * (ν (unifAt v) : ℂ) ^ (κ + 1) *
      ((GlobalTheory.SplitWeil.resCard (Fv F v) : ℂ) ^ (κ + 1)) ^ z = eps ψ ν (1 - z) := by
  have q := (GlobalTheory.CompanionTheory.IdxAd.Unif.resCard_and_uniformizer F v).1
  have q0 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  have g : gI m (psiV ψ v) ν (((unifAt v : Fv F v) ^ condExp ν)⁻¹) =
      ((GlobalTheory.SplitWeil.resCard (Fv F v) : ℂ) ^ condExp ν)⁻¹ * gauss ψ ν := by
    letI : Fintype (Res (Fv F v) (condExp ν))ˣ := Fintype.ofFinite _
    rw [gI_gauss (ϖ := unifAt v) hm hψ exists_isUnif.choose_spec (by omega) (h ▸ hν), gauss]
    congr
    exact Subsingleton.elim _ _
  rw [eps, ← h, g, q, show -(condExp ν : ℤ) * (1 - z) = (condExp ν * z : ℕ) - (condExp ν : ℕ) by push_cast; ring, zpow_sub₀ q0,
    zpow_natCast, zpow_natCast, pow_mul]
  ring
end PositivityTheory.ThKG.Std
