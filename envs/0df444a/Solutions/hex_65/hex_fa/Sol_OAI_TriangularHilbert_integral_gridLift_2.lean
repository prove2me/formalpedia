-- Prove2me | solution 2 for OAI.TriangularHilbert.integral_gridLift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T05:02:21.692197+00:00
-- url     : https://prove2.me/submissions/bd260705-fc27-4602-8b4b-cee706c60be2

-- Generated from openai/math@1581d4c lean/OAI/Analysis/TriangularHilbert/GridCell.lean:L101-L116
-- (upload_full_project.md Phase 4): solution for node OAI.TriangularHilbert.integral_gridLift. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump
import Definitions.hex_bc.hex_d8.Def_OAI_Analysis_TriangularHilbert_InitialAlgebra
import Definitions.hex_c2.hex_82.Def_OAI_Analysis_TriangularHilbert_InitialPlane
import Definitions.hex_aa.hex_58.Def_OAI_Analysis_TriangularHilbert_TotalJump
import Definitions.hex_e1.hex_8b.Def_OAI_Analysis_TriangularHilbert_IntWeak
import Definitions.hex_00.hex_b5.Def_OAI_Analysis_TriangularHilbert_StrongLayer
import Definitions.hex_09.hex_81.Def_OAI_Analysis_TriangularHilbert_IntMax
import Definitions.hex_0d.hex_95.Def_OAI_Analysis_TriangularHilbert_FiniteLineMax
import Definitions.hex_6f.hex_9b.Def_OAI_Analysis_TriangularHilbert_MeshJump
import Definitions.hex_4c.hex_06.Def_OAI_Analysis_TriangularHilbert_JumpScalar
import Definitions.hex_b2.hex_2b.Def_OAI_Analysis_TriangularHilbert_Switch
import Definitions.hex_52.hex_db.Def_OAI_Analysis_TriangularHilbert_MaskedDissipation
import Definitions.hex_9d.hex_0a.Def_OAI_Analysis_TriangularHilbert_SortedWindows
import Definitions.hex_dc.hex_ea.Def_OAI_Analysis_TriangularHilbert_MaskedActual
import Definitions.hex_24.hex_2c.Def_OAI_Analysis_TriangularHilbert_SignedCenter
import Definitions.hex_1f.hex_62.Def_OAI_Analysis_TriangularHilbert_SelectedScale
import Definitions.hex_67.hex_16.Def_OAI_Analysis_TriangularHilbert_DiscretePairing
import Definitions.hex_8a.hex_c7.Def_OAI_Analysis_TriangularHilbert_SmoothFormula
import Definitions.hex_90.hex_56.Def_OAI_Analysis_TriangularHilbert_ErrorEnvelope
import Definitions.hex_de.hex_b0.Def_OAI_Analysis_TriangularHilbert_ErrorPairing
import Definitions.hex_64.hex_5b.Def_OAI_Analysis_TriangularHilbert_HardPairing
import Definitions.hex_46.hex_64.Def_OAI_Analysis_TriangularHilbert_GridCell

-- ---- from OAI.Analysis.TriangularHilbert.GridCell ----
namespace OAI

universe uE uF

section
namespace TriangularHilbert
open MeasureTheory
open scoped BigOperators
noncomputable section

lemma volume_gridCell (h : ℝ) (i : ℤ) : volume (gridCell h i) = ENNReal.ofReal h := by
  rw [gridCell,Real.volume_Ico]
  congr 1
  ring

lemma measurableSet_gridRect (h : ℝ) (i j : ℤ) : MeasurableSet (gridRect h i j) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma volume_gridRect (h : ℝ) (i j : ℤ) : volume (gridRect h i j) = (ENNReal.ofReal h)^2 := by
  change (volume.prod volume) (gridCell h i ×ˢ gridCell h j) = _
  rw [Measure.prod_prod,volume_gridCell,volume_gridCell,pow_two]

lemma integral_gridLift (D : Finset ℤ) (h : ℝ) {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : D → D → E) (hh : 0 ≤ h) :
    (∫ z : ℝ×ℝ, gridLift D h f z) = ∑ i, ∑ j, h^2 • f i j := by
  have hi (i j : D) : Integrable ((gridRect h i j).indicator (fun _ : ℝ×ℝ => f i j)) :=
    IntegrableOn.integrable_indicator
      (integrableOn_const (μ := volume) (s := gridRect h i j) (C := f i j)
        (by rw [volume_gridRect]; finiteness)) (measurableSet_gridRect h i j)
  unfold gridLift
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator (measurableSet_gridRect h i j),setIntegral_const,measureReal_def,volume_gridRect,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hh]
end
end TriangularHilbert
end

end OAI

-- ---- platform node ----
open OAI OAI.TriangularHilbert
open MeasureTheory
open scoped BigOperators


theorem solution.{uE} : type_of% @_root_.OAI.TriangularHilbert.integral_gridLift.{uE} := @_root_.OAI.TriangularHilbert.integral_gridLift.{uE}
