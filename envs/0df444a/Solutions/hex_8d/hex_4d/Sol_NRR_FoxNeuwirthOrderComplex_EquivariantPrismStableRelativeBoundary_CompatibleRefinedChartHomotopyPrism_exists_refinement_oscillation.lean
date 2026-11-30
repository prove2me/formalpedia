-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism.exists_refinement_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:16.365163+00:00
-- url     : https://prove2.me/submissions/e41a692b-657a-40ef-b915-b3f27bd05e9f

import Definitions.hex_92.hex_b0.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleChartMapOneStep
import Definitions.hex_d9.hex_ce.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeCollarMiddlePrismEndpoints
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_b1.hex_07.Def_NRR_PrimePolyhedron_FoxNeuwirth_CompatibleRefinedChartHomotopyPrism
import Theorems.hex_60.hex_ab.Thm_NRR_Geometry_ConvexBody_isBounded
import Theorems.hex_d2.hex_04.Thm_SphereOddDegree_AffineBarycentricSubdivision_exists_diam_range_affineCompMap_lt


set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarAssignmentCompose
open AffinePositiveRayBoundary
open CompatibleRefinedChartHomotopy
open SubdivisionPrismCharts
open EquivariantPrismSubdivisionMargin
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary.VertexMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
theorem _root_.solution
    (hp : Nat.Prime p) {N : Nat} {K0 K1 : ChartMap hp N}
    (J : ChartHomotopy hp N K0 K1)
    {eps : Real} (heps : 0 < eps) :
    ∃ L : Nat, ∀ (q : PrismCell hp N L) (u v : StandardSimplex p),
      dist (refinedPrismValue hp J L q u)
        (refinedPrismValue hp J L q v) < eps := by
  classical
  let Q := BasePrismCell hp N
  haveI : Nonempty Q := ⟨(RelativeCollarMiddlePrism.defaultTopCell hp N, ⟨0, hp.pos⟩)⟩
  have huc : ∀ q : Q, UniformContinuous (basePrismValueMap hp J q) := by
    intro q
    exact CompactSpace.uniformContinuous_of_continuous
      (basePrismValueMap hp J q).continuous
  obtain ⟨delta, hdelta⟩ :
      ∃ delta : Q → Real, ∀ q, 0 < delta q ∧
        ∀ a b : Delta p, dist a b < delta q →
          dist ((basePrismValueMap hp J q) a)
            ((basePrismValueMap hp J q) b) < eps := by
    refine ⟨fun q => Classical.choose
      ((Metric.uniformContinuous_iff.1 (huc q)) eps heps), ?_⟩
    intro q
    exact Classical.choose_spec
      ((Metric.uniformContinuous_iff.1 (huc q)) eps heps)
  let ds : Finset Real := Finset.univ.image delta
  have hds : ds.Nonempty :=
    ⟨delta (Classical.choice (inferInstance : Nonempty Q)),
      Finset.mem_image_of_mem delta (Finset.mem_univ _)⟩
  let d := ds.min' hds
  have hdpos : 0 < d := by
    have hmem := Finset.min'_mem ds hds
    rcases Finset.mem_image.mp hmem with ⟨q, hq, hqe⟩
    show 0 < ds.min' hds
    rw [← hqe]
    exact (hdelta q).1
  have hdle : ∀ q : Q, d ≤ delta q := by
    intro q
    exact Finset.min'_le ds (delta q)
      (Finset.mem_image_of_mem delta (Finset.mem_univ q))
  obtain ⟨L, hL⟩ := exists_diam_range_affineCompMap_lt p d hdpos
  refine ⟨L, ?_⟩
  rintro ⟨q, rho⟩ u v
  apply (hdelta q).2
  apply lt_of_lt_of_le _ (hdle q)
  refine lt_of_le_of_lt
    (Metric.dist_le_diam_of_mem (s := Set.range (affineCompMap p L rho)) ?_ ?_ ?_) (hL rho)
  · exact (isCompact_range (affineCompMap p L rho).continuous).isBounded
  · exact ⟨StandardSimplex.toDelta u, rfl⟩
  · exact ⟨StandardSimplex.toDelta v, rfl⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.CompatibleRefinedChartHomotopyPrism
