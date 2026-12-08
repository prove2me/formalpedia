-- Prove2me | solution 1 for CityKEX.kex_approx
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:38:50.091574+00:00
-- url     : https://prove2.me/submissions/8b082b0f-36ec-4fdf-9fab-4a7b3b50c9b5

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

namespace CityKEXSol

open CityKEX

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma ebar_bd (c : Bool × Bool) : -1 ≤ ebar c ∧ ebar c ≤ 1 := by
  unfold ebar; split_ifs <;> omega

lemma absZ_intCast_le (y : ℤ) : absZ ((y : ZMod q)) ≤ y.natAbs := by
  unfold absZ
  exact ZMod.natAbs_min_of_le_div_two q _ y (by rw [ZMod.coe_valMinAbs])
    (ZMod.natAbs_valMinAbs_le _)

/-! ### hint_necessary -/

theorem hint_necessary' (f g : ZMod q → Bool)
    (h : ∀ v w : ZMod q, absZ (v - w) ≤ 1 → f v = g w) (v v' : ZMod q) : f v = f v' := by
  have h0 : ∀ v : ZMod q, f v = g v := fun v => h v v (by simp [absZ])
  have h1 : ∀ v : ZMod q, f (v + 1) = g v := fun v => h (v + 1) v (by
    have := absZ_intCast_le (q := q) 1
    simpa using this)
  have h2 : ∀ k : ℕ, f ((k : ℕ) : ZMod q) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, h1, ← h0, ih]
  rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', h2, h2]

/-! ### dbl_recon_correct -/

theorem dbl_recon_correct' (v w : ZMod q) (c : Bool × Bool)
    (h : 8 * absZ (w - v) + 4 < q) :
    recon (dbl0 w) (cross (dbl v c)) = rnd (dbl v c) := by
  have hb := ebar_bd c
  have hE : inE (dbl0 w - dbl v c) := by
    have hdvd : (q : ℤ) ∣ ((w.val : ℤ) - v.val) - (w - v).valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    have hval : (dbl0 w - dbl v c).valMinAbs = 2 * (w - v).valMinAbs + ebar c := by
      rw [ZMod.valMinAbs_spec]
      constructor
      · have e1 : dbl0 w - dbl v c
            = (((2 * ((w.val : ℤ) - v.val) + ebar c : ℤ)) : ZMod (2 * q)) := by
          unfold dbl0 dbl; push_cast; ring
        rw [e1, ZMod.intCast_eq_intCast_iff_dvd_sub]
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨-k, ?_⟩
        push_cast
        linear_combination (-2 : ℤ) * hk
      · unfold absZ at h
        rw [Set.mem_Ioc]; push_cast; constructor <;> omega
    unfold inE
    rw [hval]
    unfold absZ at h
    push_cast
    constructor <;> omega
  have := recon_correct' (dbl v c) (dbl0 w - dbl v c) hE
  rwa [add_sub_cancel] at this

/-! ### dbl_uniform -/

lemma eq_natCast_iff (v : ZMod q) (a : ℕ) : v = (a : ZMod q) ↔ v.val = a % q := by
  constructor
  · rintro rfl; exact ZMod.val_natCast q a
  · intro h
    rw [← ZMod.natCast_zmod_val v, h]
    exact (ZMod.natCast_mod a q)

lemma dbl_iff (v : ZMod q) (c : Bool × Bool) (z : ZMod (2 * q)) :
    dbl v c = z ↔ (2 * (v.val : ℤ) - ebar c = z.val ∨
      (v.val = 0 ∧ ebar c = 1 ∧ z.val + 1 = 2 * q)) := by
  have hx := ZMod.val_lt v
  have hz := ZMod.val_lt z
  have hb := ebar_bd c
  have e1 : dbl v c = (((2 * (v.val : ℤ) - ebar c : ℤ)) : ZMod (2 * q)) := by
    unfold dbl; push_cast; ring
  have e2 : z = (((z.val : ℤ)) : ZMod (2 * q)) := by simp
  rw [e1]
  conv_lhs => rw [e2]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  constructor
  · intro hd
    by_cases hneg : (z.val : ℤ) - (2 * (v.val : ℤ) - ebar c) ≤ 2 * q - 1
    · have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      left; omega
    · have hd' : (2 * (q : ℤ)) ∣ ((z.val : ℤ) - (2 * (v.val : ℤ) - ebar c)) - 2 * q :=
        dvd_sub hd (dvd_refl _)
      have h0 := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> omega)
      right; omega
  · rintro (h | ⟨h1, h2, h3⟩)
    · rw [h]; simp
    · refine ⟨1, ?_⟩; omega

theorem dbl_uniform' (z : ZMod (2 * q)) :
    (Finset.univ.filter (fun x : ZMod q × (Bool × Bool) => dbl x.1 x.2 = z)).card = 2 := by
  have hz := ZMod.val_lt z
  have hq : 0 < q := NeZero.pos q
  by_cases hev : z.val % 2 = 0
  · have hS : Finset.univ.filter (fun x : ZMod q × (Bool × Bool) => dbl x.1 x.2 = z)
        = {(((z.val / 2 : ℕ) : ZMod q), (true, false)), (((z.val / 2 : ℕ) : ZMod q), (true, true))} := by
      ext ⟨v, c1, c2⟩
      have hx := ZMod.val_lt v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      rw [dbl_iff, eq_natCast_iff, Nat.mod_eq_of_lt (by omega : z.val / 2 < q)]
      cases c1 <;> cases c2 <;> simp [ebar, -ZMod.natCast_val, -ZMod.val_eq_zero] <;> omega
    rw [hS]
    exact Finset.card_pair (by simp)
  · have hS : Finset.univ.filter (fun x : ZMod q × (Bool × Bool) => dbl x.1 x.2 = z)
        = {(((z.val / 2 : ℕ) : ZMod q), (false, false)),
           (((z.val / 2 + 1 : ℕ) : ZMod q), (false, true))} := by
      ext ⟨v, c1, c2⟩
      have hx := ZMod.val_lt v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      rw [dbl_iff, eq_natCast_iff, eq_natCast_iff, Nat.mod_eq_of_lt (by omega : z.val / 2 < q)]
      by_cases hlast : z.val / 2 + 1 < q
      · rw [Nat.mod_eq_of_lt hlast]
        cases c1 <;> cases c2 <;> simp [ebar, -ZMod.natCast_val, -ZMod.val_eq_zero] <;> omega
      · have : z.val / 2 + 1 = q := by omega
        rw [this, Nat.mod_self]
        cases c1 <;> cases c2 <;> simp [ebar, -ZMod.natCast_val, -ZMod.val_eq_zero] <;> omega
    rw [hS]
    exact Finset.card_pair (by simp)

theorem dbl_round_uniform' (b h : Bool) :
    prob (fun x : ZMod q × (Bool × Bool) => rnd (dbl x.1 x.2) = b ∧ cross (dbl x.1 x.2) = h) =
      (1 / 2) * prob (fun x : ZMod q × (Bool × Bool) => cross (dbl x.1 x.2) = h) := by
  classical
  have key : ∀ P : ZMod (2 * q) → Prop,
      prob (fun x : ZMod q × (Bool × Bool) => P (dbl x.1 x.2)) = prob P := by
    intro P
    rw [prob_eq_sum, prob_eq_sum,
      sum_fiber (fun x : ZMod q × (Bool × Bool) => dbl x.1 x.2) (fun z => if P z then (1 : ℝ) else 0)]
    have hc : ∀ z : ZMod (2 * q),
        (∑ x : ZMod q × (Bool × Bool), if dbl x.1 x.2 = z then (1 : ℝ) else 0) = 2 := by
      intro z
      rw [Finset.sum_boole]
      have := dbl_uniform' z
      exact_mod_cast this
    simp_rw [hc]
    rw [← Finset.sum_mul]
    simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card]
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    push_cast
    field_simp
    ring
  rw [key (fun z => rnd z = b ∧ cross z = h), key (fun z => cross z = h)]
  exact round_uniform' (q := 2 * q) (even_two_mul q) b h

end CityKEXSol

namespace CityKEXSol

open CityKEX Matrix

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma absZ_zero : absZ (0 : ZMod q) = 0 := by simp [absZ]

omit [NeZero q] in
lemma absZ_add (a b : ZMod q) : absZ (a + b) ≤ absZ a + absZ b := by
  unfold absZ
  exact (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

lemma absZ_neg (a : ZMod q) : absZ (-a) ≤ absZ a := by
  have h := absZ_intCast_le (q := q) (-a.valMinAbs)
  rw [Int.cast_neg, ZMod.coe_valMinAbs, Int.natAbs_neg] at h
  exact h

lemma absZ_mul (a b : ZMod q) : absZ (a * b) ≤ absZ a * absZ b := by
  have h := absZ_intCast_le (q := q) (a.valMinAbs * b.valMinAbs)
  rw [Int.cast_mul, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs, Int.natAbs_mul] at h
  exact h

omit [NeZero q] in
lemma absZ_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod q) (B : ℕ)
    (h : ∀ i ∈ s, absZ (f i) ≤ B) : absZ (∑ i ∈ s, f i) ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absZ_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul]
    have h1 := absZ_add (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self _ _)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    linarith

omit [NeZero q] in
lemma inE_of_abs (e : ZMod q) (h : 8 * absZ e < q) : inE e := by
  unfold inE; unfold absZ at h
  constructor <;> omega

theorem kex_approx' (n m nb mb Ba Bb : ℕ)
    (A : Matrix (Fin m) (Fin n) (ZMod q))
    (S : Matrix (Fin n) (Fin nb) (ZMod q)) (E : Matrix (Fin m) (Fin nb) (ZMod q))
    (S' : Matrix (Fin mb) (Fin m) (ZMod q)) (E' : Matrix (Fin mb) (Fin n) (ZMod q))
    (E'' : Matrix (Fin mb) (Fin nb) (ZMod q))
    (hS : ∀ i j, absZ (S i j) ≤ Ba) (hE : ∀ i j, absZ (E i j) ≤ Ba)
    (hS' : ∀ i j, absZ (S' i j) ≤ Bb) (hE' : ∀ i j, absZ (E' i j) ≤ Bb)
    (hE'' : ∀ i j, absZ (E'' i j) ≤ Bb) (i : Fin mb) (j : Fin nb) :
    absZ ((bobVal (aliceMsg A S E) S' E'' - aliceVal (bobMsg A S' E') S) i j) ≤
      Bb * ((m + n) * Ba + 1) := by
  have hM : bobVal (aliceMsg A S E) S' E'' - aliceVal (bobMsg A S' E') S
      = S' * E + E'' + -(E' * S) := by
    unfold bobVal aliceMsg aliceVal bobMsg
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hM, Matrix.add_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : absZ (∑ k, S' i k * E k j) ≤ m * (Bb * Ba) := by
    have := absZ_sum Finset.univ (fun k => S' i k * E k j) (Bb * Ba)
      (fun k _ => (absZ_mul _ _).trans (Nat.mul_le_mul (hS' i k) (hE k j)))
    simpa using this
  have h2 : absZ (∑ k, E' i k * S k j) ≤ n * (Bb * Ba) := by
    have := absZ_sum Finset.univ (fun k => E' i k * S k j) (Bb * Ba)
      (fun k _ => (absZ_mul _ _).trans (Nat.mul_le_mul (hE' i k) (hS k j)))
    simpa using this
  have h3 := absZ_add (∑ k, S' i k * E k j + E'' i j) (-∑ k, E' i k * S k j)
  have h4 := absZ_add (∑ k, S' i k * E k j) (E'' i j)
  have h5 := absZ_neg (∑ k, E' i k * S k j)
  have h6 := hE'' i j
  have h7 : Bb * ((m + n) * Ba + 1) = m * (Bb * Ba) + Bb + n * (Bb * Ba) := by ring
  rw [h7]
  linarith

theorem kex_agree' (n m nb mb Ba Bb : ℕ) (χa χb : Samp q)
    (ha : χa.Bdd Ba) (hb : χb.Bdd Bb) (hB : 8 * (Bb * ((m + n) * Ba + 1)) < q)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (α : AliceC χa n m nb) (ρ : BobC χb n m nb mb) :
    aliceKey (aliceVal (kexRun χa χb A α ρ).1.2.2.1 (χa.mat α.1)) (kexRun χa χb A α ρ).1.2.2.2 =
      (kexRun χa χb A α ρ).2 := by
  ext i j
  have happ := kex_approx' n m nb mb Ba Bb A (χa.mat α.1) (χa.mat α.2) (χb.mat ρ.1)
    (χb.mat ρ.2.1) (χb.mat ρ.2.2) (fun _ _ => ha _) (fun _ _ => ha _) (fun _ _ => hb _)
    (fun _ _ => hb _) (fun _ _ => hb _) i j
  have hE : inE ((aliceVal (bobMsg A (χb.mat ρ.1) (χb.mat ρ.2.1)) (χa.mat α.1)) i j
      - (bobVal (aliceMsg A (χa.mat α.1) (χa.mat α.2)) (χb.mat ρ.1) (χb.mat ρ.2.2)) i j) := by
    apply inE_of_abs
    have h1 := absZ_neg ((bobVal (aliceMsg A (χa.mat α.1) (χa.mat α.2)) (χb.mat ρ.1) (χb.mat ρ.2.2)
      - aliceVal (bobMsg A (χb.mat ρ.1) (χb.mat ρ.2.1)) (χa.mat α.1)) i j)
    rw [Matrix.sub_apply, neg_sub] at h1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 8 (h1.trans happ)) hB
  have := recon_correct' ((bobVal (aliceMsg A (χa.mat α.1) (χa.mat α.2)) (χb.mat ρ.1) (χb.mat ρ.2.2)) i j) _ hE
  rw [add_sub_cancel] at this
  exact this

end CityKEXSol

open CityKEX Matrix in
theorem solution {q : ℕ} [NeZero q] (n m nb mb Ba Bb : ℕ)
    (A : Matrix (Fin m) (Fin n) (ZMod q))
    (S : Matrix (Fin n) (Fin nb) (ZMod q)) (E : Matrix (Fin m) (Fin nb) (ZMod q))
    (S' : Matrix (Fin mb) (Fin m) (ZMod q)) (E' : Matrix (Fin mb) (Fin n) (ZMod q))
    (E'' : Matrix (Fin mb) (Fin nb) (ZMod q))
    (hS : ∀ i j, absZ (S i j) ≤ Ba) (hE : ∀ i j, absZ (E i j) ≤ Ba)
    (hS' : ∀ i j, absZ (S' i j) ≤ Bb) (hE' : ∀ i j, absZ (E' i j) ≤ Bb)
    (hE'' : ∀ i j, absZ (E'' i j) ≤ Bb) (i : Fin mb) (j : Fin nb) :
    absZ ((bobVal (aliceMsg A S E) S' E'' - aliceVal (bobMsg A S' E') S) i j) ≤
      Bb * ((m + n) * Ba + 1) :=
  CityKEXSol.kex_approx' n m nb mb Ba Bb A S E S' E' E'' hS hE hS' hE' hE'' i j
