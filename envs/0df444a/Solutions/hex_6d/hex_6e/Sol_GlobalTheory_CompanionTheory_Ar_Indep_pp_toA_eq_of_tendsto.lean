-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Indep.pp_toA_eq_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:56:51.923254+00:00
-- url     : https://prove2.me/submissions/62f9738d-50ca-41da-ab26-a54c3363e859

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b4.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SabMapId
import Definitions.hex_a5.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MapDomainRelationLiftCommutingSquare
import Definitions.hex_26.hex_13.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeComponentFactorPointStatement
import Definitions.hex_a2.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericPointFieldIsoStatement
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ImageCptReflOfGenPt
import Theorems.hex_fe.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Indep_pp_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Indep
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Indep
theorem _root_.solution (M M' : Top.RootModel Ψ N) (II : IntersectionSystem) (hconv : M.Converges II)
    (h : ∀ m : (Ψ × Fin N) →₀ ℕ, Tendsto (fun t => M.arMono II t (m.mapDomain some) -
      M'.arMono II t (m.mapDomain some)) (𝓝[>] (0:ℝ)) (𝓝 0)) (F : Top.RP Ψ N) :
    M.PP II (Top.toA F) = M'.PP II (Top.toA F) := by
  rw [F.as_sum]
  simp only [Top.toA, map_sum, rename_monomial, pp_monomial]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  obtain ⟨L, hL⟩ := hconv (m.mapDomain some)
  have hL' : Tendsto (fun t => M'.arMono II t (m.mapDomain some)) (𝓝[>] (0:ℝ)) (𝓝 L) := by
    have := hL.sub (h m)
    simpa using this
  rw [hL.limUnder_eq, hL'.limUnder_eq]
end GlobalTheory.CompanionTheory.Ar.Indep
