-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_eq_iterate_of_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:34:08.641507+00:00
-- url     : https://prove2.me/submissions/68c84bd3-3aa3-4b3a-a6f0-41b855f1a8fb

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
variable {R S T L : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (g : S →+* R) (f : R → R) (t : R) (P : R → Prop)
    (hP : ∀ x, P x → P (f x))
    (step : ∀ (m : ℕ) (x : R), P x → (∃ y, g y = t ^ (m + 1) * x) → ∃ z, g z = t ^ m * f x) :
    ∀ (m : ℕ) (x : R), P x → (∃ y, g y = t ^ m * x) → ∃ z, g z = f^[m] x := by
  intro m
  induction m with
  | zero =>
    rintro x - ⟨y, hy⟩
    exact ⟨y, by rw [hy, pow_zero, one_mul, Function.iterate_zero_apply]⟩
  | succ m ih =>
    intro x hx hex
    obtain ⟨z, hz⟩ := ih (f x) (hP x hx) (step m x hx hex)
    exact ⟨z, by rw [hz, Function.iterate_succ_apply]⟩
end GroundTheory.PAdicHodge
