-- Prove2me | solution 1 for GlobalTheory.Points.complex_points_topology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:17:17.261481+00:00
-- url     : https://prove2.me/submissions/ffe14d4d-c677-4a45-8d71-b6ebb3c9e94e

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_94.hex_ef.Thm_GlobalTheory_Points_PtsOver_t2Space
import Theorems.hex_88.hex_7a.Thm_GlobalTheory_Points_Pts_locallyCompactSpace
import Theorems.hex_0f.hex_f3.Thm_GlobalTheory_Points_PtsOver_locallyCompactSpace
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_Points_PtsOver_secondCountableTopology
import Theorems.hex_0e.hex_c5.Thm_GlobalTheory_Points_isTopologicalGroup_over
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_Points_PtsOver_compactSpace
import Theorems.hex_22.hex_90.Thm_GlobalTheory_Points_continuous_spherePt
import Theorems.hex_a9.hex_83.Thm_GlobalTheory_Points_spherePt_surjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped MonObj
namespace GlobalTheory.Points
theorem _root_.solution :
    (∀ (X : Scheme.{0}) (p : X ⟶ Sp ℂ),
      (IsSeparated p → T2Space (Pts p)) ∧
      (LocallyOfFiniteType p → LocallyCompactSpace (Pts p)) ∧
      (LocallyOfFiniteType p → QuasiCompact p → SecondCountableTopology (Pts p)) ∧
      (IsProjOver p → CompactSpace (Pts p))) ∧
    (∀ N : ℕ, ∃ π : Metric.sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1 → Pts (PSpace.str ℂ N),
      (∀ v, (π v).1 = pt (RingHom.id ℂ) v.1.ofLp (span_range_sphere v)) ∧ Continuous π ∧ Function.Surjective π) ∧
    ∀ (A : Over (Sp ℂ)) [GrpObj A], IsTopologicalGroup (𝟙_ (Over (Sp ℂ)) ⟶ A) := by
  refine ⟨fun X p => ⟨fun _ => PtsOver.t2Space p _, fun _ => PtsOver.locallyCompactSpace p _,
    fun _ _ => PtsOver.secondCountableTopology p _, fun h => PtsOver.compactSpace h _⟩, fun N => ?_,
    fun A _ => isTopologicalGroup_over A⟩
  unfold Pts
  rw [id_eq_spMap_algebraMap ℂ]
  exact ⟨spherePt (RingHom.id ℂ) N, fun _ => rfl, continuous_spherePt _, spherePt_surjective _⟩
end GlobalTheory.Points
