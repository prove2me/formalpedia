-- Prove2me | solution 1 for OAI.TriangularHilbert.Heat.finite_variance_bounds
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T03:31:26.980685+00:00
-- url     : https://prove2.me/submissions/c882fccd-bae8-452e-a1f9-80d24093f08e

import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral

open OAI OAI.TriangularHilbert OAI.TriangularHilbert.Heat
universe uι
open MatrixEnergy MeasureTheory Filter
open scoped Topology Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder


theorem solution (σ : Three → ℝ) (hσ : ∀ w, 0 < σ w) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ (∀ w, a ≤ σ w) ∧ (∀ w, σ w ≤ b) := by
  refine ⟨Finset.univ.inf' Finset.univ_nonempty σ, Finset.univ.sup' Finset.univ_nonempty σ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty σ
    rw [hw]; exact hσ w
  · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans (Finset.le_sup' _ (Finset.mem_univ 0))
  · intro w; exact Finset.inf'_le _ (Finset.mem_univ w)
  · intro w; exact Finset.le_sup' _ (Finset.mem_univ w)

