-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CptOrigin.FamTie.cuspTieOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:49:28.106802+00:00
-- url     : https://prove2.me/submissions/9c55fa7a-152e-4459-99b8-1011a313eae2

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
open GroundTheory.Heights₂.Heights.NineStatements
variable {Y : Model Xo c β} {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc}
  (Or : CptOrigin Y S₀ Dc Hd) {T T' : Set ((Σ k, J k) → ℂ)} {O' Lt : Type} [CommRing O'] [AddCommGroup Lt]
  [Module O' Lt]
variable {Or}
namespace GlobalTheory.CompanionTheory.Ar
namespace CptOrigin.FamTie
theorem _root_.solution {F : CuspFamily Dc} (h : Or.FamTie F) :
    ∃ e : ∀ a, 𝓞 E ≃+* F.O a, ∀ a, Or.CuspTieOn (e a) (F.cusp a) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun a z w hw hz hT => ?_⟩
  obtain ⟨-, rfl⟩ := hT
  exact he z w hw hz
end CptOrigin.FamTie
end GlobalTheory.CompanionTheory.Ar
