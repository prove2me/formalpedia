-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_chernTopDens_trans_cc786d7cfe1d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:23:39.077465+00:00
-- url     : https://prove2.me/submissions/f8704d4a-8917-4b62-836c-0c2e627e3681

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_60.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensIntegrable
import Theorems.hex_ed.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensIntegrable_hessC_weight_trans_6bfbbfb73bcf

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
theorem _root_.solution {L : HolLineBundle A} (W : Weight L) (j k : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ ((A.chart j).symm.trans (A.chart k)).source) :
    chernTopDens W j y = Complex.normSq (jacC ((A.chart j).symm.trans (A.chart k)) y).det *
      chernTopDens W k (((A.chart j).symm.trans (A.chart k)) y) := by
  unfold chernTopDens
  rw [hessC_weight_trans W j k hy]
  set J := jacC ((A.chart j).symm.trans (A.chart k)) y
  set H := hessC (W.φ k ∘ (A.chart k).symm) (((A.chart j).symm.trans (A.chart k)) y)
  set c : ℂ := ((1 / Real.pi : ℝ) : ℂ)
  have h1 : c • (Jᵀ * H * J.map (starRingEnd ℂ)) = Jᵀ * (c • H) * J.map (starRingEnd ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have h2 : (J.map (starRingEnd ℂ)).det = starRingEnd ℂ J.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h2,
    show J.det * (c • H).det * starRingEnd ℂ J.det = ((Complex.normSq J.det : ℝ) : ℂ) * (c • H).det by
      rw [← Complex.mul_conj]; ring,
    Complex.re_ofReal_mul]
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensIntegrable
