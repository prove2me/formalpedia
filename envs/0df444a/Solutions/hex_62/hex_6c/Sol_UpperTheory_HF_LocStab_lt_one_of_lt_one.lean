-- Prove2me | solution 1 for UpperTheory.HF.LocStab.lt_one_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:21:52.936129+00:00
-- url     : https://prove2.me/submissions/d811c232-0e88-40f1-a2bb-9cff59ade852

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
import Theorems.hex_8d.hex_f4.Thm_UpperTheory_HF_LocStab_exists_compare
import Theorems.hex_6d.hex_6f.Thm_UpperTheory_HF_LocStab_norm_int_le
import Theorems.hex_b1.hex_6b.Thm_UpperTheory_HF_LocStab_norm_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.HF.LocStab
theorem _root_.solution (c c' : E →+* PadicAlgCl l) (v : HeightOneSpectrum (𝓞 E))
    (hc : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1)
    (hc' : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c' (x : E)‖ < 1) (x : E) (hx : ‖c x‖ < 1) :
    ‖c' x‖ < 1 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  have hb0 : (b : 𝓞 E) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbE : ((b : 𝓞 E) : E) ≠ 0 := by exact_mod_cast hb0
  have ha0 : ((a : 𝓞 E) : E) ≠ 0 := by
    intro h
    apply hx0
    change ((a : 𝓞 E) : E) / ((b : 𝓞 E) : E) = 0
    simp [h]
  obtain ⟨d, t, hd, h | h⟩ := exists_compare v a b
  · exfalso
    have hdE : ((d : 𝓞 E) : E) ≠ 0 := by
      intro h0
      apply hd
      have : d = 0 := by exact_mod_cast h0
      simp [this]
    have hE : ((d : 𝓞 E) : E) * (b : E) = (t : E) * (a : E) := by exact_mod_cast congrArg (fun y : 𝓞 E => (y : E)) h
    have htE : ((t : 𝓞 E) : E) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hE
      exact (mul_ne_zero hdE hbE) hE
    have hxe : (algebraMap (𝓞 E) E a) / (algebraMap (𝓞 E) E b) = (d : E) / (t : E) := by
      change ((a : 𝓞 E) : E) / ((b : 𝓞 E) : E) = _
      field_simp
      linear_combination -hE
    rw [hxe, map_div₀, norm_div, norm_unit c v hc hd] at hx
    have ht := norm_int_le c t
    have ht0 : 0 < ‖c (t : E)‖ := norm_pos_iff.2 (by simpa using htE)
    rw [div_lt_one ht0] at hx
    linarith
  · have hdE : ((d : 𝓞 E) : E) ≠ 0 := by
      intro h0
      apply hd
      have : d = 0 := by exact_mod_cast h0
      simp [this]
    have hE : ((d : 𝓞 E) : E) * (a : E) = (t : E) * (b : E) := by exact_mod_cast congrArg (fun y : 𝓞 E => (y : E)) h
    have hxe : (algebraMap (𝓞 E) E a) / (algebraMap (𝓞 E) E b) = (t : E) / (d : E) := by
      change ((a : 𝓞 E) : E) / ((b : 𝓞 E) : E) = _
      field_simp
      linear_combination hE
    rw [hxe] at hx ⊢
    rw [map_div₀, norm_div, norm_unit c v hc hd, div_one] at hx
    rw [map_div₀, norm_div, norm_unit c' v hc' hd, div_one]
    exact (hc' t).1 ((hc t).2 hx)
end UpperTheory.HF.LocStab
