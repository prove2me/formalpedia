-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.VsLaws.compLaws_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:12:28.515573+00:00
-- url     : https://prove2.me/submissions/24e6e53a-928c-4c9b-9028-9c6ec3e731c8

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsBijectiveKappa
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_1d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntAll
import Definitions.hex_75.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntFrExtOfGoodLevel
import Definitions.hex_86.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NumberFieldFinitePlaceCompletionEmbedding
import Definitions.hex_c4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ModuliExistsNumberFieldPointStatement
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_87.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCover
import Definitions.hex_0a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspOnRestrict
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_ec.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CardLower
import Definitions.hex_d7.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodDatumParameters
import Theorems.hex_10.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Plug_VsLaws_idem_val
import Theorems.hex_0c.hex_24.Thm_Formalism_L2_Pj_BaseRows_evalWD
import Theorems.hex_a6.hex_6b.Thm_Formalism_L2_Pj_locFld
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_88.hex_fe.Thm_GlobalTheory_CompBij_exists_bijection
import Theorems.hex_2c.hex_c5.Thm_GlobalTheory_CompRestr_idem_mem_sec
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_Exist_comp_nonempty_finite_genFr_trdeg
import Theorems.hex_3c.hex_60.Thm_GlobalTheory_Exist_intFrExt_of_good
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_86.hex_48.Thm_GlobalTheory_IntegralFrames_intAll
import Theorems.hex_1c.hex_5b.Thm_GlobalTheory_LevGeo_Laws_evalWD
import Theorems.hex_d2.hex_b1.Thm_GlobalTheory_LevGeo_Laws_unTest
import Theorems.hex_08.hex_b6.Thm_GlobalTheory_Reg_genFrEx_and_genFromTest
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_a1.hex_7e.Thm_GlobalTheory_T_xoNumPt_of_p_add_q_pos
import Theorems.hex_73.hex_80.Thm_GlobalTheory_TransferCompare_evalWD_framed
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_0a.hex_3f.Thm_GlobalTheory_locFld
import Theorems.hex_a2.hex_4f.Thm_GlobalTheory_partI_closed
import Theorems.hex_ba.hex_b4.Thm_P2M_Formalism_L2_PjFree_intFrNe_of__7f5ea7e93907
import Theorems.hex_ba.hex_e0.Thm_P2M_Formalism_L2_Pj_intFrNe_of__09d84d5bf866


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug
open GlobalTheory.CompanionTheory.Ar.Plug.VsLaws
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Plug.VsLaws
theorem _root_.solution (hN : N1ab) (hN' : N1c) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
    (hpq : 1 ≤ Dw.p + Dw.q) (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) (hF : FnAlgClosed Xo c)
    (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ))
    (hT : ∀ σ, GoodEmb c σ → ∀ k x,
      FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) ((U σ).un k x))
    (hC : ∀ σ, GoodEmb c σ → ∀ a n, Dom a n → ∀ k, ∀ γ ∈ ((U σ).X k).Γ, ((U σ).X k).χ (laU (U σ) a n k) γ = 1) :
    ∃ h e', CompLaws U h e' := by
  obtain ⟨h, hgt⟩ := GlobalTheory.Reg.genFrEx_and_genFromTest E H Dw l Xo c
  have hB := GlobalTheory.abelianSchemeLaws_all.1.secBaseChange
  have hTw := GlobalTheory.abelianSchemeLaws_all.2.secTwist
  obtain ⟨κ, hb, -⟩ := GlobalTheory.CompBij.exists_bijection (U c.F.val.toRingHom) rfl (hU _ rfl) hF h
  refine ⟨h, GlobalTheory.FlatLine.idem, ?_⟩
  exact
    { comps := by
        rw [Nat.card_congr (Equiv.ofBijective κ hb), Nat.card_eq_fintype_card]
      ne := (GlobalTheory.Exist.comp_nonempty_finite_genFr_trdeg E H Dw l Xo c hpq).1
      genT := hgt h
      evalWD := GlobalTheory.TransferCompare.evalWD_framed _ _
      unf := hU
      unTest := hT
      chiTriv := hC
      ptNe := intFrNe_of' (GlobalTheory.T.xoNumPt_of_p_add_q_pos hN' E H Dw l Xo c hpq) GlobalTheory.locFld
        (GlobalTheory.Exist.intFrExt_of_good GlobalTheory.partI_closed hN hB hTw E H Dw l Xo c hpq hg)
      intAll := GlobalTheory.IntegralFrames.intAll GlobalTheory.partI_closed hN hB hTw E H Dw l Xo c hpq hg
      e_sec := GlobalTheory.CompRestr.idem_mem_sec
      e_val := idem_val h }
end GlobalTheory.CompanionTheory.Ar.Plug.VsLaws
