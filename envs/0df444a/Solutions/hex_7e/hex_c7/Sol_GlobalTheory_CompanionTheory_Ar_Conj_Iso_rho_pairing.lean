-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.Iso.rho_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:40:07.002555+00:00
-- url     : https://prove2.me/submissions/104cd8ec-5063-4217-bbeb-85ced04d7f60

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Definitions.hex_00.hex_69.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransport
import Theorems.hex_49.hex_6c.Thm_PositivityTheory_HtPt_Ca_iso_rho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.Iso
namespace GlobalTheory.CompanionTheory.Ar.Conj.Iso
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (B₂ : FB R d O) (φ ψ : Pt R 1 d) (lam : PS R 2 d), IsIso B B₂ φ ψ lam → lin φ 1 * lin ψ 1 = 1 ∧ lin ψ 1 * lin φ 1 = 1 ∧ Function.Bijective (transH φ ψ lam) ∧ (∀ a, rho B a * lin φ 1 = lin φ 1 * rho B₂ a) ∧ (∀ a, rhoH B a ∘ₗ transH φ ψ lam = transH φ ψ lam ∘ₗ rhoH B₂ a) ∧ ∀ y y', pairH B (transH φ ψ lam y) (transH φ ψ lam y') = pairH B₂ y y' :=
  PositivityTheory.HtPt.Ca.iso_rho
end GlobalTheory.CompanionTheory.Ar.Conj.Iso
