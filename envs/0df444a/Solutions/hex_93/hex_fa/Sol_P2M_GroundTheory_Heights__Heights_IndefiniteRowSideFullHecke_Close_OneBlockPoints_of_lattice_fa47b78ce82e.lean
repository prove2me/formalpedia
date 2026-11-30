-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_of_lattice_fa47b78ce82e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:16.771196+00:00
-- url     : https://prove2.me/submissions/dfcb0e85-e83d-47d2-8628-7f7fd03ef08b

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_92.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PointHeightDegreeHypotheses
import Definitions.hex_8b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsNatMulIsIntegralFin
import Theorems.hex_a6.hex_07.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_sum_mul_oneBlockForms_fa474e575734
import Theorems.hex_81.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_isDualBasis_oneBlockForms_3d71cfff492b
import Theorems.hex_76.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_latticeIdeal_oneBlockForms_dd26453c3fed
import Theorems.hex_44.hex_23.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_eq_latticePoint_iff_13db18f299e8
import Theorems.hex_25.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_coneToPairs_pairsToCone_cb2efb3ff96c
import Theorems.hex_be.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_OneBlockPoints_recover_152c4149f89c
import Theorems.hex_36.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_mem_conePoints_iff_a6c2c57083d0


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
open Classical
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
theorem _root_.solution (hA : Heights.OneBlockPoints.Statement) : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints.Statement := by
  intro K _ _ d om i
  obtain _ | e := d
  · exact absurd om.index_nonempty (not_nonempty_iff.mpr inferInstance)
  obtain ⟨h1, -, h3⟩ := hA K i (oneBlockSize e i) (HermLattice.standard K (i + 1))
    (oneBlockForms om) (isDualBasis_oneBlockForms om)
  choose R hR using h3
  let Minv : Matrix (K →+* ℂ) (Fin (e + 1)) ℂ := Matrix.of fun σ m ↦ R σ 0 ((oneBlockIndex e i).symm (m, 0))
  have hM : Minv * embMat om = 1 := by
    ext σ τ
    have h := hR σ 0 τ 0
    rw [sum_mul_oneBlockForms] at h
    simp only [Matrix.mul_apply, embMat, Matrix.of_apply, Minv, Matrix.one_apply]
    rw [h]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · simp [hστ, Ne.symm hστ]
  refine ⟨fun z hz ↦ ?_, ⟨Minv, hM, (mul_eq_one_comm_of_equiv (embEquiv om).symm).mp hM⟩, recover om⟩
  rw [← coneToPairs_pairsToCone z, ← mem_conePoints_iff, ← latticeIdeal_oneBlockForms] at hz
  obtain ⟨σ, ⟨w, hw, hzw⟩, huniq⟩ := h1 _ hz
  refine ⟨σ, ⟨w, hw, ?_⟩, fun τ ⟨w', hw', hzw'⟩ ↦ huniq τ ⟨w', hw', ?_⟩⟩
  · have := (eq_latticePoint_iff om _ σ w).mp hzw
    rwa [coneToPairs_pairsToCone] at this
  · rw [eq_latticePoint_iff, coneToPairs_pairsToCone]
    exact hzw'
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.OneBlockPoints
