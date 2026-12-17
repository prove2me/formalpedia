-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.WitTr.GeoDivTr.geoTiedP_divTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:06:03.159655+00:00
-- url     : https://prove2.me/submissions/0448e2e3-007f-40e6-ae28-33fdfbc98f86

import Definitions.hex_a8.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLocalDataTransportDivision
import Definitions.hex_2e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisionLocalDataPreservedDivisionLatticeChange
import Theorems.hex_9a.hex_4d.Thm_GlobalTheory_Mem_Top_Bl_WitTr_GeoDivTr_heq_mdlT
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Db GlobalTheory.Mem.Top.Bl.WitTr NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.WitTr
open Formalism.L2.Geo
open Formalism.L2.Geo.PadPkg renaming md → padMd
open Formalism.L2.Geo.CompatiblePlaces' renaming md → tiedMd
open GlobalTheory.Mem.Top.Bl.WitTr.GeoDivTr
variable {D : D7} (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ)
set_option maxHeartbeats 8000000
namespace GlobalTheory.Mem.Top.Bl.WitTr.GeoDivTr
theorem _root_.solution {X : DivX D} {inK : X.Lev → ℕ → Prop} (hg : GeoTiedP X inK) :
    GeoTiedP (divTr N h X) inK := by
  obtain ⟨F, ePl, eC, hT, hJ, hC, hI, hL⟩ := hg
  refine ⟨famT N h F, ePl, eC, ⟨⟨hT.shv.lev, fun w hw => hT.shv.shv (datBk N h w) hw⟩,
    ⟨hT.pl.wt, hT.pl.jc, fun w hw => hT.pl.mp (datBk N h w) hw, ?_, fun w hw => hT.pl.curveM (datBk N h w) hw,
      fun w hw => hT.pl.degM (datBk N h w) hw, fun w hw => hT.pl.htMdl (datBk N h w) hw,
      fun w hw => hT.pl.htCurve (datBk N h w) hw⟩, ⟨fun j h1 h2 c => hT.geo.yv j h1 h2 c, fun j h1 h2 c => hT.geo.ybd j h1 h2 c,
      fun j h1 h2 c la => hT.geo.lw j h1 h2 c la⟩, hT.lev_κg⟩, hJ, hC,
    fun w w' hs hk hj hw hw' => hI (datBk N h w) (datBk N h w') hs hk hj hw hw', fun w M => hL (datBk N h w) M⟩
  intro w hw p _ la
  have hS := hT.shv.shv (datBk N h w) hw
  have hM : (X.shv w.S w.κ).N = (datBk N h w).N := by rw [show w.S = (datBk N h w).S from rfl, show w.κ = (datBk N h w).κ from rfl, hS]; rfl
  have hj : (X.shv w.S w.κ).j = (datBk N h w).j := by rw [show w.S = (datBk N h w).S from rfl, show w.κ = (datBk N h w).κ from rfl, hS]; rfl
  have hrk : DV.rkOf (DV.PsiOf D (X.jC p la)) (X.shv w.S w.κ).N (X.shv w.S w.κ).j =
      DV.rkOf (DV.PsiOf D (F.jC p (ePl p la))) (datBk N h w).N (datBk N h w).j := by
    rw [hT.pl.jc p la, hM, hj]
  exact heq_mdlT N h _ _ (hT.pl.mp (datBk N h w) hw p la) hM hrk (tiedMd hT.pl (datBk N h w) hw p la)
end GlobalTheory.Mem.Top.Bl.WitTr.GeoDivTr
