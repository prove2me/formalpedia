-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_exists_levi_weight_constant_1137f56aa557
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:42:42.667964+00:00
-- url     : https://prove2.me/submissions/031acb3a-0cfa-4ed0-a29d-de533aa3ab0d

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_7c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartLeviThGe
import Definitions.hex_e4.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
import Definitions.hex_dd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETailLog
import Definitions.hex_f3.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PKaehlerBound
import Definitions.hex_11.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormHolo
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEWeight
import Theorems.hex_27.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_kaehler_nonneg_42ca53d2dcb4
import Theorems.hex_55.hex_42.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_abs_le_global_f507302d4074
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_add_smul levi_re_analytic levi_zero)
open ReciprocityTheory.AnForm.A (regMax regMax_thm regMaxLevi_thm tmax le_tmax tmax_le)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh logNormSec)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution [CompactSpace X] {A : FinHolAtlas D X} (Om : KaehlerForm A) {L : LocPot X}
    (hL : IsPotential A L) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (k : Fin A.n) (y : Fin D → ℂ),
      y ∈ (A.chart k).target → ∀ v : Fin D → ℂ,
        2 * c₀ * levi (L.φ ((A.chart k).symm y) ∘ (A.chart k).symm) y v ≤
          levi (Om.pot.φ ((A.chart k).symm y) ∘ (A.chart k).symm) y v := by
  obtain ⟨M, hM0, hM⟩ := levi_abs_le_global A isCompact_univ L Om.pot hL Om.isPot Om.pos
  refine ⟨1 / (2 * (M + 1)), by positivity, fun k y hy v => ?_⟩
  set q := (A.chart k).symm y
  have h1 := hM q k y ⟨hy, L.mem_U q, Om.pot.mem_U q⟩ v
  have h2 := levi_kaehler_nonneg Om q k ⟨hy, Om.pot.mem_U q⟩ v
  have h3 := le_abs_self (levi (L.φ q ∘ (A.chart k).symm) y v)
  have hM1 : 0 < M + 1 := by linarith
  rw [show 2 * (1 / (2 * (M + 1))) = (M + 1)⁻¹ by field_simp, inv_mul_le_iff₀ hM1]
  nlinarith
end GroundTheory.Heights₂.Heights.AnalyticLimit
