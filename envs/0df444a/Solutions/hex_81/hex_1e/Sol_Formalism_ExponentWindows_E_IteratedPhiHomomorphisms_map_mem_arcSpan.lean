-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.map_mem_arcSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:21:30.914947+00:00
-- url     : https://prove2.me/submissions/8f985073-d9c3-4892-bfc8-585df016ff3f

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_c4.hex_9e.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_mem_dv
import Theorems.hex_0e.hex_a4.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_hom_phiIt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L') (c : ZMod n) (ell : ℕ)
    (Λ : PowerSeries O) : ∀ v ∈ L.W c ell Λ, h.f v ∈ L'.W c ell Λ := by
  have hp : L.pull (c - (ell : ZMod n)) ell ≤ (L'.pull (c - (ell : ZMod n)) ell).comap h.f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    show h.f (L.phiIt _ _ u) ∈ L'.pull _ _
    rw [hom_phiIt]
    exact Submodule.subset_span ⟨h.f u, h.map_N _ u hu, rfl⟩
  intro v hv
  have h1 : Λ • v ∈ L.pull (c - (ell : ZMod n)) ell := mem_dv.1 hv
  have h2 := hp h1
  refine mem_dv.2 ?_
  rw [← map_smul]
  exact h2
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
