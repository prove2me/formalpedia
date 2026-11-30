-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_densIn_eq_19a05acb1aac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:33:41.20013+00:00
-- url     : https://prove2.me/submissions/785cb7d6-e289-41c2-84f0-0525f45c1d83

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
import Theorems.hex_aa.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_trans_source_eq_d8b563c83487
import Theorems.hex_36.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_chernTopDens_trans_ac5ab58f10d8
import Theorems.hex_15.hex_39.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_dens_trans_eb00675478ce

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable [MeasurableSpace X] [BorelSpace X]
variable {L : HolLineBundle A}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
theorem _root_.solution (W : Weight L) (dV : SmoothVolume A) (j k : Fin A.n) {x : X}
    (hx : x ∈ (A.chart j).source ∩ (A.chart k).source) :
    densIn W dV j x = densIn W dV k x := by
  have hy : A.chart j x ∈ ((A.chart j).symm.trans (A.chart k)).source := by
    rw [trans_source_eq]
    exact ⟨(A.chart j).map_source hx.1,
      Set.mem_preimage.2 (by rw [(A.chart j).left_inv hx.1]; exact hx.2)⟩
  have hT : ((A.chart j).symm.trans (A.chart k)) (A.chart j x) = A.chart k x := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, (A.chart j).left_inv hx.1]
  have hc := chernTopDens_trans W j k hy
  have hd := dens_trans dV j k hy
  rw [hT] at hc hd
  set n := Complex.normSq (jacC ((A.chart j).symm.trans (A.chart k)) (A.chart j x)).det
  have hpos : 0 < dV.dens j (A.chart j x) := dV.pos j _ ((A.chart j).map_source hx.1)
  have hn : n ≠ 0 := by
    intro h0; rw [hd, h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
  unfold densIn
  rw [hc, hd, show (D.factorial : ℝ) * (n * dV.dens k (A.chart k x)) =
    n * ((D.factorial : ℝ) * dV.dens k (A.chart k x)) by ring, mul_div_mul_left _ _ hn]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
