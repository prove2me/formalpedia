-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.exists_positive_homotopy_norm_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:17:13.493136+00:00
-- url     : https://prove2.me/submissions/860cdf63-0775-4c6c-ad58-7538ae6d7544

import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin

set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
theorem _root_.solution
    (hp : Nat.Prime p)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁) :
    ∃ M : Real, 0 < M ∧
      ∀ z : Realization p × Set.Icc (0 : Real) 1, M ≤ ‖H.map z‖ := by
  have hcont : Continuous
      (fun z : Realization p × Set.Icc (0 : Real) 1 => ‖H.map z‖) :=
    H.map.continuous.norm
  obtain ⟨z₀, hz₀⟩ :=
    IsCompact.exists_isMinOn
      (isCompact_univ :
        IsCompact (Set.univ : Set (Realization p × Set.Icc (0 : Real) 1)))
      ⟨Classical.choice inferInstance, Set.mem_univ _⟩ hcont.continuousOn
  refine ⟨‖H.map z₀‖, ?_, ?_⟩
  · exact norm_pos_iff.mpr (H.zeroFree z₀.1 z₀.2)
  · intro z
    exact hz₀.2 (Set.mem_univ z)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
