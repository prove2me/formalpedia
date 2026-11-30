-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece.mem_Xo_of_offBd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:42:17.202242+00:00
-- url     : https://prove2.me/submissions/d66c58e2-0916-4655-b892-40bb48888faf

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
open ReciprocityTheory.AnForm.M (LocPot)
open GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece
theorem _root_.solution {a : Fin D.nCharts} {t : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ} (ht : t ∈ offBd D a) :
    (D.chart a).γ t ∈ D.Xo := ⟨(D.chart a).mem t ht.1, ht.2⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.SncPiece
