-- Prove2me | solution 1 for CityKEX.round_uniform_given_cross
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:38:45.943865+00:00
-- url     : https://prove2.me/submissions/65397352-afdf-466d-ae4d-89d6fcc4de1b

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEXSol

open CityKEX

/-! ### probability tools -/

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  unfold prob
  rw [Finset.sum_boole]
  congr!

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun ω => by simp [h ω])

lemma prob_split {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun ω => E ω ∧ F ω) + prob (fun ω => ¬ E ω ∧ F ω) = prob F := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h1 : E ω <;> by_cases h2 : F ω <;> simp [h1, h2]

lemma sum_fiber {Ω Z : Type*} [Fintype Ω] [Fintype Z] [DecidableEq Z] (X : Ω → Z) (g : Z → ℝ) :
    ∑ ω, g (X ω) = ∑ z, g z * (∑ ω, if X ω = z then (1 : ℝ) else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp

/-! ### rounding in terms of `val` -/

variable {q : ℕ} [NeZero q]

lemma rnd_iff (v : ZMod q) : rnd v = true ↔ q ≤ 4 * v.val ∧ 4 * v.val < 3 * q := by
  have hx := ZMod.val_lt v
  unfold rnd
  rw [decide_eq_true_iff]
  rcases lt_or_ge (4 * v.val) q with h | h
  · have : (4 * v.val + q) / (2 * q) = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; omega
  · rcases lt_or_ge (4 * v.val) (3 * q) with h' | h'
    · have : (4 * v.val + q) / (2 * q) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this]; omega
    · have : (4 * v.val + q) / (2 * q) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this]; omega

lemma cross_iff (v : ZMod q) :
    cross v = true ↔ (q ≤ 4 * v.val ∧ 4 * v.val < 2 * q) ∨ 3 * q ≤ 4 * v.val := by
  have hx := ZMod.val_lt v
  unfold cross
  rw [decide_eq_true_iff]
  rcases lt_or_ge (4 * v.val) q with h | h
  · have : 4 * v.val / q = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; omega
  · rcases lt_or_ge (4 * v.val) (2 * q) with h' | h'
    · have : 4 * v.val / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this]; omega
    · rcases lt_or_ge (4 * v.val) (3 * q) with h'' | h''
      · have : 4 * v.val / q = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [this]; omega
      · have : 4 * v.val / q = 3 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [this]; omega

lemma inI_self (v : ZMod q) (hr : ¬ rnd v = true) : inI (cross v) v := by
  rw [rnd_iff] at hr
  by_cases hc : cross v = true
  · have hc' := (cross_iff v).mp hc
    rw [hc]; simp only [inI, ↓reduceIte]; omega
  · have hcf : cross v = false := by simpa using hc
    rw [cross_iff] at hc
    rw [hcf]; simp only [inI, Bool.false_eq_true, ↓reduceIte]; omega

theorem recon_correct' (v e : ZMod q) (he : inE e) : recon (v + e) (cross v) = rnd v := by
  have hx := ZMod.val_lt v
  by_cases hr : rnd v = true
  · rw [hr]; unfold recon; rw [decide_eq_true_iff]
    rintro ⟨e', he', hI⟩
    rw [rnd_iff] at hr
    unfold inE at he he'
    have hux := ZMod.val_lt (v + e - e')
    have hdvd : (q : ℤ) ∣ ((v + e - e').val : ℤ) - (v.val + e.valMinAbs - e'.valMinAbs) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    by_cases hc : cross v = true
    · rw [hc] at hI; rw [cross_iff] at hc; simp only [inI, ↓reduceIte] at hI
      have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
      omega
    · have hcf : cross v = false := by simpa using hc
      rw [cross_iff] at hc
      rw [hcf] at hI; simp only [inI, Bool.false_eq_true, ↓reduceIte] at hI
      have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
      omega
  · have hrf : rnd v = false := by simpa using hr
    rw [hrf]; unfold recon; rw [decide_eq_false_iff_not, not_not]
    exact ⟨e, he, by rw [add_sub_cancel_right]; exact inI_self v hr⟩

/-! ### the half shift, even modulus -/

lemma val_add_half (hq : Even q) (v : ZMod q) :
    (v + ((q / 2 : ℕ) : ZMod q)).val = if v.val < q / 2 then v.val + q / 2 else v.val - q / 2 := by
  have hx := ZMod.val_lt v
  have hq0 : 0 < q := NeZero.pos q
  obtain ⟨k, rfl⟩ := hq
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (a := (k + k) / 2) (by omega)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

lemma cross_half (hq : Even q) (v : ZMod q) : cross (v + ((q / 2 : ℕ) : ZMod q)) = cross v := by
  have hx := ZMod.val_lt v
  rw [Bool.eq_iff_iff, cross_iff, cross_iff, val_add_half hq]
  obtain ⟨k, rfl⟩ := hq
  split_ifs <;> omega

lemma rnd_half (hq : Even q) (v : ZMod q) : rnd (v + ((q / 2 : ℕ) : ZMod q)) = !rnd v := by
  have hx := ZMod.val_lt v
  have key : rnd (v + ((q / 2 : ℕ) : ZMod q)) = true ↔ ¬ rnd v = true := by
    rw [rnd_iff, rnd_iff, val_add_half hq]
    obtain ⟨k, rfl⟩ := hq
    split_ifs <;> omega
  cases hA : rnd (v + ((q / 2 : ℕ) : ZMod q)) <;> cases hB : rnd v <;> simp [hA, hB] at key ⊢

lemma half_add_half (hq : Even q) : ((q / 2 : ℕ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) = 0 := by
  rw [← Nat.cast_add]
  obtain ⟨k, rfl⟩ := hq
  have : (k + k) / 2 + (k + k) / 2 = k + k := by omega
  rw [this]; exact ZMod.natCast_self _

theorem round_uniform' (hq : Even q) (b h : Bool) :
    prob (fun v : ZMod q => rnd v = b ∧ cross v = h) =
      (1 / 2) * prob (fun v : ZMod q => cross v = h) := by
  have h1 := prob_split (fun v : ZMod q => rnd v = b) (fun v : ZMod q => cross v = h)
  have h2 : prob (fun v : ZMod q => rnd v = b ∧ cross v = h)
      = prob (fun v : ZMod q => ¬ rnd v = b ∧ cross v = h) := by
    refine prob_equiv (Equiv.addRight ((q / 2 : ℕ) : ZMod q)) _ _ (fun v => ?_)
    simp only [Equiv.coe_addRight, rnd_half hq, cross_half hq]
    cases b <;> cases rnd v <;> simp
  linarith

end CityKEXSol

open CityKEX Matrix in
theorem solution {q : ℕ} [NeZero q] (hq : Even q) (b h : Bool) :
    prob (fun v : ZMod q => rnd v = b ∧ cross v = h) =
      (1 / 2) * prob (fun v : ZMod q => cross v = h) :=
  CityKEXSol.round_uniform' hq b h
