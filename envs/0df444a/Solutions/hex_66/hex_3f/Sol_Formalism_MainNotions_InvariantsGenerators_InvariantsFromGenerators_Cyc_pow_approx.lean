-- Prove2me | solution 1 for Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc.pow_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:05:50.955587+00:00
-- url     : https://prove2.me/submissions/25a33863-1c7c-406d-a919-3bbffc851cb8

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Theorems.hex_71.hex_eb.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_Cyc_norm_le_inv_of_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
variable {l : ℕ} [hl : Fact l.Prime]
namespace Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
theorem _root_.solution (hl2 : l ≠ 2) (u : ℤ_[l]) (hu : ‖u - 1‖ = (l : ℝ)⁻¹) (c : ℤ_[l]) (hc : ‖c - 1‖ < 1)
    (n : ℕ) : ∃ k : ℕ, ‖u ^ k - c‖ ≤ (l : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
  have hp := hl.out
  have h3 : 3 ≤ l := by have := hp.two_le; omega

  have hu1 : u - 1 ∈ Ideal.span {(l : ℤ_[l]) ^ 1} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, hu]; simp
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hu1
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hp.pos
  have hrn : ‖r‖ = 1 := by
    have : ‖u - 1‖ = ‖r‖ * (l : ℝ)⁻¹ := by rw [← hr, pow_one, norm_mul, PadicInt.norm_p]
    rw [hu] at this
    have hne : (l : ℝ)⁻¹ ≠ 0 := inv_ne_zero hlpos.ne'
    field_simp at this
    linarith

  set a : ℤ := ((PadicInt.toZModPow (n + 1) r).val : ℤ) with ha_def
  have ha_cast : (a : ZMod (l ^ (n + 1))) = PadicInt.toZModPow (n + 1) r := by
    rw [ha_def, Int.cast_natCast, ZMod.natCast_zmod_val]
  have ha : ¬ (l : ℤ) ∣ a := by
    intro hdvd
    have h1 : (a : ZMod (l ^ 1)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hdvd
    have h2 : (a : ZMod (l ^ 1)) = PadicInt.toZModPow 1 r := by
      rw [← PadicInt.zmod_cast_comp_toZModPow 1 (n + 1) (by omega), RingHom.comp_apply, ← ha_cast, map_intCast]
    rw [h2, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, hrn] at h1
    have : (l : ℝ) ^ (-((1 : ℕ) : ℤ)) < 1 := by
      rw [Nat.cast_one, zpow_neg_one]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    linarith
  have hord : orderOf (1 + (l : ZMod (l ^ (n + 1))) ^ 1 * a) = l ^ n :=
    ZMod.orderOf_one_add_mul_prime_pow hp 1 one_ne_zero (by omega) a ha n
  have hub : PadicInt.toZModPow (n + 1) u = 1 + (l : ZMod (l ^ (n + 1))) ^ 1 * a := by
    have : u = 1 + (l : ℤ_[l]) ^ 1 * r := by rw [pow_one, mul_comm]; rw [pow_one] at hr; rw [hr]; ring
    rw [this, map_add, map_one, map_mul, map_pow, map_natCast, ha_cast]

  have huu : IsUnit (PadicInt.toZModPow (n + 1) u) := by
    apply IsUnit.map
    rw [PadicInt.isUnit_iff]
    have : u = 1 + (u - 1) := by ring
    rw [this]
    have h1 : ‖(u - 1)‖ < ‖(1 : ℤ_[l])‖ := by
      rw [hu, norm_one]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    rw [← norm_one (α := ℤ_[l])]
    exact PadicInt.norm_add_eq_max_of_ne (ne_of_lt h1).symm |>.trans (max_eq_left h1.le)
  have hcu : IsUnit (PadicInt.toZModPow (n + 1) c) := by
    apply IsUnit.map
    rw [PadicInt.isUnit_iff]
    have : c = 1 + (c - 1) := by ring
    rw [this]
    have h1 : ‖(c - 1)‖ < ‖(1 : ℤ_[l])‖ := by rw [norm_one]; exact hc
    rw [← norm_one (α := ℤ_[l])]
    exact PadicInt.norm_add_eq_max_of_ne (ne_of_lt h1).symm |>.trans (max_eq_left h1.le)
  set U := huu.unit
  set C := hcu.unit
  have hdiv : l ^ 1 ∣ l ^ (n + 1) := pow_dvd_pow l (by omega)
  haveI : NeZero (l ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hker : ∀ x : ℤ_[l], ‖x - 1‖ < 1 → ∀ hx : IsUnit (PadicInt.toZModPow (n + 1) x), hx.unit ∈ (ZMod.unitsMap hdiv).ker := by
    intro x hx hxu
    rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_def, Units.coe_map, IsUnit.unit_spec]
    change ZMod.castHom hdiv (ZMod (l ^ 1)) (PadicInt.toZModPow (n + 1) x) = 1
    rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow 1 (n + 1) (by omega),
      ← sub_eq_zero, ← map_one (PadicInt.toZModPow 1), ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact norm_le_inv_of_lt_one _ hx
  have hUk : U ∈ (ZMod.unitsMap hdiv).ker := hker u (by rw [hu]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) huu
  have hCk : C ∈ (ZMod.unitsMap hdiv).ker := hker c hc hcu

  have hcardG : Nat.card (ZMod (l ^ (n + 1)))ˣ = l ^ n * (l - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
  have hcardH : Nat.card (ZMod (l ^ 1))ˣ = l - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, pow_one, Nat.totient_prime hp]
  have hrange : (ZMod.unitsMap hdiv).range = ⊤ := MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective hdiv)
  have hcardK : Nat.card (ZMod.unitsMap hdiv).ker = l ^ n := by
    have h1 := Subgroup.card_mul_index (ZMod.unitsMap hdiv).ker
    rw [Subgroup.index_ker, hrange, Subgroup.card_top, hcardH, hcardG] at h1
    have hl1 : 0 < l - 1 := by omega
    exact Nat.eq_of_mul_eq_mul_right hl1 h1
  have hzp : Subgroup.zpowers U = (ZMod.unitsMap hdiv).ker := by
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]; exact hUk
    · rw [hcardK, Nat.card_zpowers, ← orderOf_units, IsUnit.unit_spec, hub, hord]
  rw [← hzp, ← mem_powers_iff_mem_zpowers] at hCk
  obtain ⟨k, hk⟩ := hCk
  refine ⟨k, ?_⟩
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_pow,
    sub_eq_zero]
  have := congrArg Units.val hk
  simpa [U, C] using this
end Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.Cyc
