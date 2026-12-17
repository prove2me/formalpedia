-- Prove2me | solution 1 for GlobalTheory.AscFin.stdAt_pcBF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:34.45956+00:00
-- url     : https://prove2.me/submissions/8d9fa971-74fd-472d-b78b-82b1010c311e

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_2f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittCoreInclusionMemCompletedHomLattice
import Definitions.hex_55.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelVectorFiniteDatumIsThetaVacuumOff
import Definitions.hex_92.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitMemModulusDivConjugateIdealStatement
import Definitions.hex_45.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFiniteAdeleSupportedDivPrimeToPlaceStatement
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardLatticeOffS0
import Theorems.hex_df.hex_c6.Thm_P2M_GlobalTheory_AscFin_StdOff_latO_negSp_le__1e8ef70ddb6f
import Theorems.hex_0c.hex_e3.Thm_GlobalTheory_AscFin_StdOff_depLat_iff_at
import Theorems.hex_82.hex_0d.Thm_GlobalTheory_AscFin_StdOff_latO_shiftId
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_4e.hex_48.Thm_GlobalTheory_FinPlLoc_mem_idOff_iff
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.FinPlLoc (idem mem_idOff_iff idem_mul_self)
open GlobalTheory.AscFinWit (mem_latO_at idem_mem_latO mxAt_mul mxAt_mul')
noncomputable section
open GlobalTheory.AscFin.StdOff GlobalTheory.FinZeta.VacOff
namespace GlobalTheory.AscFin
theorem _root_.solution : OnStd fun {D} _ _ {sc} {G} W F => ∀ ρ (h : 2 * ρ + 2 ≤ D.R.m), ∀ v ∉ G.pl.S0,
    StdAt (F.dB ρ h) (F.dJ ρ h) (pcBF W F ρ h) (G.Λ (.grid (2 * ρ + 2) 0)) (G.Λ (.grid (2 * ρ + 1) 0)) v := by
  classical
  intro D _ T L _ _ sc G W _ _ F _ ρ h v hv
  have hoff : ∀ PP ∈ G.pl.W0, PP.under (𝓞 D.host.F) ≠ v := fun PP hPP e => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hPP
    exact hv (by rw [← e, G.pl.under_w hu]; exact hu)
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun ξ hξ => ?_⟩
  · have hu := mxAt_mul' ha (F.dB ρ h).pX
    exact depLat_iff_at hoff _ hu
  · refine ⟨idem D (· = v) • a, fun i j => (mem_idOff_iff _ _).2 (by
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, ← mul_assoc, idem_mul_self, sub_self]), ?_⟩
    rw [HypDec.extX_apply, Matrix.smul_mul]
    exact idem_mem_latO (latO_negSp_le' _ _ _ _ _ ha.1)
  · have hu := mxAt_mul' (mxAt_mul (F.dJ ρ h).jX hξ) (F.dB ρ h).p0
    show (F.dB ρ h).ext0 _ ((F.dJ ρ h).incX _ ξ) ∈ latBig G (2 * ρ + 1) ↔ _
    exact (mem_latO_at hu).trans (by rw [latO_shiftId G v hv]; exact Iff.rfl)
end GlobalTheory.AscFin
