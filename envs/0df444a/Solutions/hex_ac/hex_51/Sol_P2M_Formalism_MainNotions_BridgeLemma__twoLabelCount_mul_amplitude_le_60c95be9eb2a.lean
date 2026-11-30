-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__twoLabelCount_mul_amplitude_le_60c95be9eb2a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:15:51.207727+00:00
-- url     : https://prove2.me/submissions/5a049312-afa2-426d-85d4-17d8be901c59

import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6b.hex_bf.Thm_P2M_Formalism_MainNotions_BridgeLemma__mul_sqrt_div_mul_sqrt_div_le_a87fee8277d6
import Theorems.hex_90.hex_b0.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_cmp_a7ef8b6202f9
import Theorems.hex_a6.hex_9d.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_P_one_le_2612578d043a
import Theorems.hex_8e.hex_1f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nZ_pos_baa115fbe95b
import Theorems.hex_23.hex_dc.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_HHZ_b7a3e2a78e25
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed
import Theorems.hex_bd.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rDD_nonneg_e898063cccae
import Theorems.hex_58.hex_e7.Thm_P2M_Formalism_MainNotions_BridgeLemma__smallTermBound_nonneg_6a62139ffe69
import Theorems.hex_52.hex_fb.Thm_P2M_Formalism_MainNotions_BridgeLemma__two_le_gg_of_count_hypotheses_42c126c4a580


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q)
    (hq1 : 12 * (c * (D.R.rS : ℝ) ^ 2) + C2 * (D.R.m : ℝ) ^ 2 / 2 + |C2 * (D.R.m : ℝ) ^ 4| +
      12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1))
    (x y : GramM D) (hx : wordPairGramGood X u u' large₂ c x) (hy : wordPairGramGood X u u' large₂ c y) :
    twoLabelCount D large₂ u u' c x y * (smallTermAmplitude D large₂ u u' c C2 Ch δ C0 q x * rows_al D large₂ u u' c C2 Ch δ q y) ≤
      labelPairConstant D large₂ u u' c C2 Ch δ C0 * (sizeZ D large₂.sc.b Ch x ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)) *
        sizeZ D large₂.sc.b Ch y ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2))) := by
  have hrd := d_rdE_pos h.hH.1
  have hb2 := d_two_le_b D large₂
  have hg : 0 ≤ gg D := by linarith [two_le_gg_of_count_hypotheses h.hH.1]
  have hC0 : 0 ≤ C0 := by linarith [h.hH.1.2.2]
  have hΓ : 0 < GamS D large₂ := by unfold GamS; exact Real.exp_pos _
  have hcr : 0 ≤ c * (D.R.rS : ℝ) ^ 2 := mul_nonneg h.hc (by positivity)
  unfold smallTermAmplitude rows_al labelPairConstant
  refine mul_sqrt_div_mul_sqrt_div_le (a2 := C2 * (D.R.m : ℝ) ^ 2) (a4 := C2 * (D.R.m : ℝ) ^ 4)
    (dq := 2 * (q : ℝ) / ((D.R.rS : ℝ) + 1)) (hS₁ := HHZ D large₂.sc.b c x) (hS₂ := HHZ D large₂.sc.b c y)
    (h4₁ := HHZ D large₂.sc.b c x) (h4₂ := HHZ D large₂.sc.b c y) (hV₁ := HHZ D large₂.sc.b c x) (hV₂ := HHZ D large₂.sc.b c y)
    (rows_P_one_le D large₂ c Ch) (rows_one_le_sizeZ _ _ _) (rows_one_le_sizeZ _ _ _)
    (rows_one_le_HHZ D large₂ h.hc x) (rows_one_le_HHZ D large₂ h.hc y) (rows_one_le_HHZ D large₂ h.hc x) (rows_one_le_HHZ D large₂ h.hc y)
    (rows_one_le_HHZ D large₂ h.hc x) (rows_one_le_HHZ D large₂ h.hc y)
    (rows_HHZ_cmp hrd (by linarith) c Ch x) (rows_HHZ_cmp hrd (by linarith) c Ch y)
    (rows_HHZ_cmp hrd (by linarith) c Ch x) (rows_HHZ_cmp hrd (by linarith) c Ch y)
    (rows_HHZ_cmp hrd (by linarith) c Ch x) (rows_HHZ_cmp hrd (by linarith) c Ch y) hcr hcr hcr hΓ.le
    (by unfold logHeightExp; exact (Real.exp_pos _).le) (mul_nonneg (by linarith [h.hδ]) (rows_rDD_nonneg D u'))
    (smallTermBound_nonneg D large₂ hg u u' hC0) (rows_nZ_pos Y h hx) (rows_nZ_pos Y h hy) (pow_nonneg h.hc _) ?_ ?_ ?_ ?_ ?_
  · unfold twoLabelCount
    exact (min_le_left _ _).trans (le_of_eq (by unfold wordPairSwapBound gramPairQuadrupleBound wordPairGramNorm; rfl))
  · unfold twoLabelCount
    exact (min_le_right _ _).trans (le_of_eq (by unfold wordPairSwapBound gramPairQuadrupleBound wordPairGramNorm; rfl))
  · unfold smallTermLoss; rfl
  · unfold rows_l; rfl
  · have e : 2 * (q : ℝ) / ((D.R.rS : ℝ) + 1) / 2 = (q : ℝ) / ((D.R.rS : ℝ) + 1) := by ring
    rw [e]; linarith
end Formalism.MainNotions.BridgeLemma₂
