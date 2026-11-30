-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.ptsat_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:17:28.110816+00:00
-- url     : https://prove2.me/submissions/f3df6f5d-781a-47e9-b614-acd89bfdad8e

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_f7.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexConjugationHermCompatStatement
import Definitions.hex_aa.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CMadens
import Definitions.hex_3a.hex_8c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CPtsat
import Theorems.hex_cd.hex_63.Thm_PositivityTheory_UnitarySelfGeneration_ptsat_segre
import Theorems.hex_c3.hex_96.Thm_PositivityTheory_UnitarySelfGeneration_ptsat_cons
import Theorems.hex_1d.hex_0c.Thm_PositivityTheory_UnitarySelfGeneration_ptsat_mem
import Theorems.hex_8c.hex_b8.Thm_PositivityTheory_UnitarySelfGeneration_ptsat_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
  {Ψ Ψ' : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution (h : ∀ w, Ψ' w = star (Ψ (star w))) {y w} (hw : w ∈ fibre P Ψ' y) :
    star w ∈ fibre P Ψ (star y) := by
  obtain ⟨z, hz, rfl, h2⟩ := hw
  exact ⟨star z, ptsat_mem hz, ptsat_segre z, by rw [ptsat_symm h, star_star, h2, ptsat_cons]⟩
end PositivityTheory.UnitarySelfGeneration
