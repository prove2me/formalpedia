-- Prove2me | solution 1 for GlobalTheory.AdForm.DeepMove.inv_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:57.204988+00:00
-- url     : https://prove2.me/submissions/8391d054-bbe4-4536-92dd-8802917afc84

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_cf.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIffOfCarries
import Definitions.hex_dc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNsmulMemStdHom
import Definitions.hex_f4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtToEAfOfIsIdemSum
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_29.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HalfMatrixMoveDeepCongruenceBound
import Theorems.hex_f7.hex_4b.Thm_GlobalTheory_AdForm_DeepMove_one_entry_le
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.DeepMove
variable {R Γ : Type} [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
namespace GlobalTheory.AdForm.DeepMove
theorem _root_.solution {n : ℕ} (X Y : Matrix (Fin n) (Fin n) R) (hXY : X * Y = 1) {ε : Γ} (hε : ε < 1)
    (hX : ∀ r s, v ((X - 1) r s) ≤ ε) : ∀ r s, v ((Y - 1) r s) ≤ ε := by
  have hY : Y - 1 = -((X - 1) * Y) := by
    rw [Matrix.sub_mul, hXY, Matrix.one_mul, neg_sub]
  have hb : ∀ r s, v (Y r s) ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨r, s, hrs⟩ := hcon
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ (fun p : Fin n × Fin n => v (Y p.1 p.2))
      ⟨(r, s), Finset.mem_univ _⟩
    have hm : 1 < v (Y p.1 p.2) := lt_of_lt_of_le hrs (hp (r, s) (Finset.mem_univ _))
    have h2 : v ((Y - 1) p.1 p.2) < v (Y p.1 p.2) := by
      rw [hY, Matrix.neg_apply, Valuation.map_neg, Matrix.mul_apply]
      refine lt_of_le_of_lt (Valuation.map_sum_le _ (g := ε * v (Y p.1 p.2)) fun k _ => ?_) ?_
      · rw [map_mul]
        exact mul_le_mul' (hX _ _) (hp (k, p.2) (Finset.mem_univ _))
      · exact mul_lt_of_lt_one_left (zero_lt_one.trans hm) hε
    have e : Y p.1 p.2 = (1 : Matrix (Fin n) (Fin n) R) p.1 p.2 + (Y - 1) p.1 p.2 := by
      rw [Matrix.sub_apply]; ring
    have h3 : v (Y p.1 p.2) < v (Y p.1 p.2) := by
      calc v (Y p.1 p.2) = v ((1 : Matrix (Fin n) (Fin n) R) p.1 p.2 + (Y - 1) p.1 p.2) := by rw [← e]
        _ ≤ max (v ((1 : Matrix (Fin n) (Fin n) R) p.1 p.2)) (v ((Y - 1) p.1 p.2)) := Valuation.map_add _ _ _
        _ < v (Y p.1 p.2) := max_lt ((one_entry_le v _ _).trans_lt hm) h2
    exact lt_irrefl _ h3
  intro r s
  rw [hY, Matrix.neg_apply, Valuation.map_neg, Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  calc _ ≤ ε * 1 := mul_le_mul' (hX _ _) (hb _ _)
    _ = ε := mul_one _
end GlobalTheory.AdForm.DeepMove
