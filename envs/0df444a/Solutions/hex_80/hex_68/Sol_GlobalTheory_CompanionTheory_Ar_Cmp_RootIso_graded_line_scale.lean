-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.graded_line_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:57.021875+00:00
-- url     : https://prove2.me/submissions/97c9c576-b281-4c85-9df1-9ef92222d097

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
variable {Ω : Type} [Field Ω] {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
theorem _root_.solution (L : Lat ξ E) {r : ℕ} {b₁ b₂ : Fin r → E} (j : Fin r) {μ : Ω}
    (hF : flagStep Ω b₁ j = flagStep Ω b₂ j) (h : b₁ j - μ • b₂ j ∈ flagStep Ω b₂ j) (p : Cpt ξ) {x : Ω}
    (hx : x ∈ L.gr b₁ j p) : μ * x ∈ L.gr b₂ j p := by
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨v, hv, hd⟩ := ht
    refine Submodule.subset_span ⟨v, hv, ?_⟩
    rw [hF] at hd
    have : v - (μ * t) • b₂ j = (v - t • b₁ j) + t • (b₁ j - μ • b₂ j) := by
      simp only [smul_sub, smul_smul, mul_comm t μ]
      abel
    rw [this]
    exact add_mem hd (Submodule.smul_mem _ _ h)
  | zero => simp
  | add a c _ _ ha hc => rw [mul_add]; exact add_mem ha hc
  | smul c a _ ha =>
    have : μ * c • a = c • (μ * a) := by
      show μ * ((c : Ω) * a) = (c : Ω) * (μ * a)
      ring
    rw [this]
    exact Submodule.smul_mem _ _ ha
end GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
