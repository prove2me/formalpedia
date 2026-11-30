-- Prove2me | solution 1 for GlobalTheory.Published.PoitouTate.Model.exists_containsAbove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:36:57.810887+00:00
-- url     : https://prove2.me/submissions/5fa5f21e-fe15-4bfb-8512-8bf6e840c2d7

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model
namespace GlobalTheory.Published.PoitouTate.Model
theorem _root_.solution (F : Type) [Field F] [NumberField F] (l : ℕ) [hl : Fact l.Prime] :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ContainsAbove S l := by
  have h0 : Ideal.span {((l : ℕ) : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hl.out.ne_zero
  refine ⟨(Ideal.finite_factors h0).toFinset, fun v hv => ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact Ideal.dvd_span_singleton.2 hv
end GlobalTheory.Published.PoitouTate.Model
