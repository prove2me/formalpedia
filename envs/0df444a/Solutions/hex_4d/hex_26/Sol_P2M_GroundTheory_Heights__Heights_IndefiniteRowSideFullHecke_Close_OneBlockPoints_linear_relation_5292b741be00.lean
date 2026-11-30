-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_linear_relation_5292b741be00
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:33:20.382455+00:00
-- url     : https://prove2.me/submissions/0a364e8b-846b-42a7-9700-41e639303844

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
import Theorems.hex_ce.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_latticeForm_sum_zsmul_5d159962edbd
import Theorems.hex_48.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_evalCone_eq_cf74c104fe90

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (mConeMap mCoordIdeal mcPts)
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
theorem _root_.solution {r N : ℕ} {φ : Fin (N + 1) → Fin (r + 1) → K} {z : Cone (fun _ : Unit ↦ N) ℂ}
    (hz : z ∈ Heights.conePoints (latticeIdeal φ) ℂ) (c c' : Fin (N + 1) → ℤ)
    (hc : ∑ b, c b • φ b = ∑ b, c' b • φ b) : ∑ b, c b • z () b = ∑ b, c' b • z () b := by
  have hmem : (∑ b, (c b - c' b) • X ⟨(), b⟩ : MvPolynomial (Coord (fun _ : Unit ↦ N)) ℤ) ∈
      latticeIdeal φ := by
    rw [latticeIdeal, RingHom.mem_ker, map_sum]
    simp only [map_zsmul, latticeMap, coe_eval₂Hom, eval₂_X]
    rw [latticeForm_sum_zsmul]
    simp only [sub_smul, Finset.sum_sub_distrib, hc, sub_self]
    simp [latticeForm]
  have h := hz.2 _ hmem
  rw [evalCone_eq] at h
  simp only [sub_smul, Finset.sum_sub_distrib, map_sub, map_sum, map_zsmul, eval₂Hom_X'] at h
  exact sub_eq_zero.mp h
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
