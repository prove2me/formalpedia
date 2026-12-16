-- Prove2me | solution 1 for GlobalTheory.ShortDet.normW_mul_pull_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:18:29.842492+00:00
-- url     : https://prove2.me/submissions/e3ec49ba-93b5-4db9-b16c-29f93d2972a3

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsSupLatticeSplitOverComponents
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_OneMemSecAndSecInfEqBot
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_c5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeOfDetEqZero
import Theorems.hex_13.hex_d2.Thm_GlobalTheory_ShortDet_petAt_mul_le
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_f3.hex_93.Thm_Formalism_L2_Pj_goodEmb_goodOf
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_3f.hex_62.Thm_GlobalTheory_AllWt_mem_cuspW
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ShortDet
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.LevDesc GlobalTheory.CompHS
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut LevelMod)
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l} {r : ℕ}
variable {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ} {V : (c.F →+* ℂ) → HSp D}
  {dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r}
namespace GlobalTheory.ShortDet
theorem _root_.solution (hpq : 1 ≤ Dw.p + Dw.q) (hA : l.A.Coprime l.M)
    (hd : ∀ σ, GoodEmb c σ → ∀ g, (dict σ g).2 ∈ ((U σ).X (dict σ g).1).dom)
    (hk : ∀ G : WTZ D.host.E, Even G.2 → KeepsCusp U G ∧ ∀ (γ : LevelAut Dw l) (f g : cuspW Xo c U G),
      (g : Rul Xo c) = pull Xo c γ f → ∀ σ, normW U x V dict G σ g = normW U x V dict G σ f)
    {G₀ : WTZ D.host.E} (hG₀ : Even G₀.2) {u : Rul Xo c} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ σ z, homN (U (goodOf c σ)) x G₀ u z ≤ B) (γ : LevelAut Dw l) (G : WTZ D.host.E) (f : cuspW Xo c U G)
    (g : cuspW Xo c U (G + G₀)) (hG : Even G.2) (hg : (g : Rul Xo c) = f * pull Xo c γ u) (σ : c.F →+* ℂ) :
    normW U x V dict _ σ g ≤ B * normW U x V dict G σ f := by
  obtain ⟨k₁, n₁⟩ := hk G hG
  obtain ⟨k₂, n₂⟩ := hk (G + G₀) (hG.add hG₀)
  rw [← n₁ γ⁻¹ f ⟨_, k₁ γ⁻¹ _ f.2⟩ rfl, ← n₂ γ⁻¹ g ⟨_, k₂ γ⁻¹ _ g.2⟩ rfl]
  have e : pull Xo c γ⁻¹ g = pull Xo c γ⁻¹ f * u := by
    rw [hg, map_mul, ← (isRightAct_pull hpq hA).2, mul_inv_cancel, (isRightAct_pull hpq hA).1]
  show petW U x V dict _ σ (pull Xo c γ⁻¹ g) ≤ B * petW U x V dict G σ (pull Xo c γ⁻¹ f)
  rw [e]
  exact petAt_mul_le _ x _ _ (hd _ (goodEmb_goodOf c σ)) hG hG₀
    ((mem_cuspW.1 (k₁ γ⁻¹ _ f.2)).2 _ (goodEmb_goodOf c σ)) hB (hu σ)
end GlobalTheory.ShortDet
