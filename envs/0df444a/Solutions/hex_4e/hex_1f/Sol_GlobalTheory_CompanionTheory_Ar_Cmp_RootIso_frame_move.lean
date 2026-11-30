-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.frame_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:11:20.90304+00:00
-- url     : https://prove2.me/submissions/5c6f6ad0-05c2-464f-acec-cd7e1217a5b9

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_21.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeLatticeQuotientFormsStatement
import Definitions.hex_64.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagVectorBundleTransportStatement
import Definitions.hex_be.hex_80.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLinesStatement
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Theorems.hex_0e.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_regAt_eq
import Theorems.hex_d7.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_span_ring_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {ξ' : Spec (CommRingCat.of Ω) ⟶ X'}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
theorem _root_.solution (e : X' ≅ X) (hξ : ξ' ≫ e.hom = ξ) {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V']
    [Module Ω V'] (φ : V ≃ₗ[Ω] V') {L : Lat ξ V} {L' : Lat ξ' V'} (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1)
    (hL : ∀ v : V, v ∈ L ⟨e.hom q.1, h⟩ ↔ φ v ∈ L' q) {r : ℕ} {b : Fin r → V}
    (hb : L.IsFrameAt b ⟨e.hom q.1, h⟩) : L'.IsFrameAt (fun k => φ (b k)) q := by
  refine ⟨hb.1.map' (φ : V →ₗ[Ω] V') (LinearEquiv.ker φ), ?_⟩
  ext x
  have e1 : x ∈ L' q ↔ φ.symm x ∈ L ⟨e.hom q.1, h⟩ := by
    rw [hL]
    simp
  have e2 : ∀ R : Subring Ω, Submodule.span R (Set.range fun k => φ (b k)) =
      (Submodule.span R (Set.range b)).map ((φ : V →ₗ[Ω] V').restrictScalars R) := by
    intro R
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [e1, hb.2, span_ring_congr (regAt_eq e hξ q h), e2, Submodule.mem_map]
  constructor
  · intro hx
    exact ⟨_, hx, by simp⟩
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
end GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
