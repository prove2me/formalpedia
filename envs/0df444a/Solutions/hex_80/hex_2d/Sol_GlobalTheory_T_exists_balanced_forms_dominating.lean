-- Prove2me | solution 1 for GlobalTheory.T.exists_balanced_forms_dominating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:36:43.291036+00:00
-- url     : https://prove2.me/submissions/1e652a53-79ce-4a49-a512-c0930645e8c8

import Mathlib
import Definitions.hex_af.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsBalancedFormsDominating
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_bf.hex_2c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsBalancedFormsDominatingStatement
import Theorems.hex_52.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Fan_contact_inter_rcone_spanned


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X] (ι : Type) [Finite ι] (a : ι → X) (m : ℕ) (u : Fin m → LinearMap.BilinForm ℤ X), (∀ i y z, u i y z = u i z y) → (∀ i y, 0 ≤ u i y y) → ∃ (s : ℕ) (γ : Fin s → LinearMap.BilinForm ℤ X), (∀ i, γ i ∈ balForms bar X) ∧ (∀ i y, 0 ≤ γ i y y) ∧ (∀ i, toReal (γ i) ∈ contact bar a) ∧ ∀ B ∈ contact bar a, B ∈ rcone u → B ∈ rcone γ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.contact_inter_rcone_spanned | exact GlobalTheory.CompanionTheory.Ar.Fan.contact_inter_rcone_spanned | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.contact_inter_rcone_spanned <;> assumption)
end _root_.GlobalTheory.T
