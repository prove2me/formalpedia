-- Prove2me | solution 1 for CityKEX.kex_secure
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:38:51.268251+00:00
-- url     : https://prove2.me/submissions/f685d373-449b-4302-8ee7-a093855a3ba4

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

open CityKEX Matrix

/-! ### more probability tools -/

lemma prob_guess {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Bool → Ω → Bool) :
    prob (fun w : Bool × Ω => (f w.1 w.2 == w.1) = true) =
      1 / 2 + (prob (fun ω => f true ω = true) - prob (fun ω => f false ω = true)) / 2 := by
  classical
  simp only [prob_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod,
    Fintype.card_bool]
  have h : ∀ ω, (if (f false ω == false) = true then (1 : ℝ) else 0)
      = 1 - (if f false ω = true then 1 else 0) := by
    intro ω; cases f false ω <;> simp
  have h' : ∀ ω, (if (f true ω == true) = true then (1 : ℝ) else 0)
      = (if f true ω = true then 1 else 0) := by
    intro ω; cases f true ω <;> simp
  simp only [h, h', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
  ring

lemma prob_guess' {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Ω'] (e : Ω ≃ Bool × Ω')
    (F : Ω → Prop) (f : Bool → Ω' → Bool)
    (h : ∀ ω, F ω ↔ (f (e ω).1 (e ω).2 == (e ω).1) = true) :
    prob F = 1 / 2 + (prob (fun ω => f true ω = true) - prob (fun ω => f false ω = true)) / 2 := by
  rw [← prob_guess f]
  exact prob_equiv e F _ h

lemma prob_drop {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y] (E : X → Prop) :
    prob (fun w : X × Y => E w.1) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have hc : ∀ x : X, (∑ _y : Y, if E x then (1 : ℝ) else 0)
      = (Fintype.card Y : ℝ) * (if E x then 1 else 0) := fun x => by simp
  simp_rw [hc]
  rw [← Finset.mul_sum]
  have hN : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  by_cases hX : (Fintype.card X : ℝ) = 0
  · simp [hX]
  · field_simp

def e5 (α β γ δ κ : Type*) : (α × β × γ × δ × κ) ≃ (α × β × γ × δ) × κ where
  toFun w := ((w.1, w.2.1, w.2.2.1, w.2.2.2.1), w.2.2.2.2)
  invFun v := (v.1.1, v.1.2.1, v.1.2.2.1, v.1.2.2.2, v.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma prob_drop5 {α β γ δ κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype κ]
    [Nonempty κ] (E : α × β × γ × δ → Prop) :
    prob (fun w : α × β × γ × δ × κ => E (w.1, w.2.1, w.2.2.1, w.2.2.2.1)) = prob E :=
  (prob_equiv (e5 α β γ δ κ) _ (fun w : (α × β × γ × δ) × κ => E w.1) (fun _ => Iff.rfl)).trans
    (prob_drop E)

lemma fin_lp (P1 P0 R1 U1 R2 U2 : ℝ) (h1 : R1 = 1 / 2 + (P1 - P0) / 2) (h2 : R2 = U1)
    (h3 : U2 = 1 / 2) : |P1 - P0| ≤ 2 * |R1 - U1| + 2 * |R2 - U2| := by
  rw [abs_le]
  have b1 := le_abs_self (R1 - U1)
  have b2 := neg_abs_le (R1 - U1)
  have b3 := le_abs_self (R2 - U2)
  have b4 := neg_abs_le (R2 - U2)
  constructor <;> linarith

/-! ### reindexing -/

def reA (α γ δ κ μ ν : Type*) : ((α × Bool × γ × δ) × κ × μ × ν) ≃ Bool × (α × κ × (μ × ν) × γ × δ) where
  toFun w := (w.1.2.1, (w.1.1, w.2.1, (w.2.2.1, w.2.2.2), w.1.2.2.1, w.1.2.2.2))
  invFun v := ((v.2.1, v.1, v.2.2.2.2.1, v.2.2.2.2.2), v.2.2.1, v.2.2.2.1.1, v.2.2.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def reB (α γ δ : Type*) : ((α × Bool × γ) × δ) ≃ Bool × (α × γ × δ) where
  toFun w := (w.1.2.1, (w.1.1, w.1.2.2, w.2))
  invFun v := ((v.2.1, v.1, v.2.2.1), v.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {q : ℕ} [NeZero q] {n m nb mb : ℕ}

/-- reindexing of the second reduction's real world as the first reduction's uniform world. -/
def e2 (α X : Type) (q n m nb mb : ℕ) :
    ((α × Bool × Key nb mb) × Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q) ×
        (Fin m → Fin mb → X) × (Fin n ⊕ Fin nb → Fin mb → X)) ≃
      ((α × Bool × ((Fin mb → Fin m → X) × (Fin mb → Fin n → X) × (Fin mb → Fin nb → X)) ×
          Key nb mb) × Matrix (Fin m) (Fin n) (ZMod q) × Matrix (Fin m) (Fin nb) (ZMod q)) where
  toFun w := ((w.1.1, w.1.2.1, ((fun i k => w.2.2.1 k i), (fun i j => w.2.2.2 (Sum.inl j) i),
      (fun i j => w.2.2.2 (Sum.inr j) i)), w.1.2.2),
    (Matrix.of fun k j => w.2.1 (Sum.inl j) k), (Matrix.of fun k j => w.2.1 (Sum.inr j) k))
  invFun v := ((v.1.1, v.1.2.1, v.1.2.2.2),
    (Matrix.of fun s k => Sum.elim (fun j => v.2.1 k j) (fun j => v.2.2 k j) s),
    (fun k i => v.1.2.2.1.1 i k),
    (fun s i => Sum.elim (fun j => v.1.2.2.1.2.1 i j) (fun j => v.1.2.2.1.2.2 i j) s))
  left_inv w := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext s k; cases s <;> rfl
    · funext s i; cases s <;> rfl
  right_inv v := rfl

omit [NeZero q] in
lemma red2_msg (χb : Samp q) (M : Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q))
    (Sc : Fin m → Fin mb → χb.Ω) (Ec : Fin n ⊕ Fin nb → Fin mb → χb.Ω) :
    (Matrix.of fun i j => (M * χb.mat Sc + χb.mat Ec) (Sum.inl j) i : Matrix (Fin mb) (Fin n) (ZMod q))
      = bobMsg (Matrix.of fun k j => M (Sum.inl j) k) (χb.mat fun i k => Sc k i)
          (χb.mat fun i j => Ec (Sum.inl j) i) := by
  ext i j
  simp [bobMsg, Matrix.mul_apply, Samp.mat, mul_comm]

omit [NeZero q] in
lemma red2_val (χb : Samp q) (M : Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q))
    (Sc : Fin m → Fin mb → χb.Ω) (Ec : Fin n ⊕ Fin nb → Fin mb → χb.Ω) :
    (Matrix.of fun i j => (M * χb.mat Sc + χb.mat Ec) (Sum.inr j) i : Matrix (Fin mb) (Fin nb) (ZMod q))
      = bobVal (Matrix.of fun k j => M (Sum.inr j) k) (χb.mat fun i k => Sc k i)
          (χb.mat fun i j => Ec (Sum.inr j) i) := by
  ext i j
  simp [bobVal, Matrix.mul_apply, Samp.mat, mul_comm]

/-! ### the flip -/

def flipv (u : Bool) (y : ZMod q) : ZMod q :=
  if (u != rnd y) = true then y + ((q / 2 : ℕ) : ZMod q) else y

lemma cross_flip (hq : Even q) (u : Bool) (y : ZMod q) : cross (flipv u y) = cross y := by
  unfold flipv; split_ifs
  · exact cross_half hq y
  · rfl

lemma rnd_flip (hq : Even q) (u : Bool) (y : ZMod q) : rnd (flipv u y) = u := by
  unfold flipv; split_ifs with h
  · rw [rnd_half hq]; cases u <;> cases hy : rnd y <;> simp [hy] at h ⊢
  · cases u <;> cases hy : rnd y <;> simp [hy] at h ⊢

lemma flip_flip (hq : Even q) (u : Bool) (y : ZMod q) : flipv (rnd y) (flipv u y) = y := by
  by_cases h : (u != rnd y) = true
  · have h1 : flipv u y = y + ((q / 2 : ℕ) : ZMod q) := by unfold flipv; rw [if_pos h]
    rw [h1]; unfold flipv
    rw [rnd_half hq, if_pos (by cases rnd y <;> rfl), add_assoc, half_add_half hq, add_zero]
  · have h1 : flipv u y = y := by unfold flipv; rw [if_neg h]
    rw [h1]; unfold flipv
    rw [if_neg (by cases rnd y <;> simp)]

/-- the involution exchanging "real key" and "uniform key" in the uniform world. -/
def flipE (hq : Even q) (α : Type) (n m nb mb : ℕ) :
    (α × Key nb mb × Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q) ×
        Matrix (Fin n ⊕ Fin nb) (Fin mb) (ZMod q)) ≃
      (α × Key nb mb × Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q) ×
        Matrix (Fin n ⊕ Fin nb) (Fin mb) (ZMod q)) :=
  Function.Involutive.toPerm
    (fun w => (w.1, (Matrix.of fun i j => rnd (w.2.2.2 (Sum.inr j) i)), w.2.2.1,
      (Matrix.of fun s i => Sum.elim (fun j => w.2.2.2 (Sum.inl j) i)
        (fun j => flipv (w.2.1 i j) (w.2.2.2 (Sum.inr j) i)) s)))
    (by
      intro w
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
      · funext i j
        exact rnd_flip hq _ _
      · funext s i
        cases s with
        | inl j => rfl
        | inr j => exact flip_flip hq _ _)

theorem kex_secure' (hq : Even q) (n m nb mb : ℕ) (χa χb : Samp q)
    (D : KEXAdv q n m nb mb) :
    advKEX χa χb D ≤ 2 * advMLWE χa χa (kexRed1 χb D) + 2 * advMLWE χb χb (kexRed2 D) := by
  -- first reduction, real world
  have hg := prob_guess'
    (reA D.Ω (BobC χb n m nb mb) (Key nb mb) (Matrix (Fin m) (Fin n) (ZMod q))
      (Fin n → Fin nb → χa.Ω) (Fin m → Fin nb → χa.Ω))
    (fun w => (kexRed1 χb D).run w.1 w.2.1 (w.2.1 * χa.mat w.2.2.1 + χa.mat w.2.2.2) = true)
    (fun β v => D.run v.1 (kexRun χa χb v.2.1 v.2.2.1 v.2.2.2.1).1
      (if β then (kexRun χa χb v.2.1 v.2.2.1 v.2.2.2.1).2 else v.2.2.2.2))
    (fun w => Iff.rfl)
  have ha := prob_drop5 (κ := Key nb mb)
    (fun w : D.Ω × Matrix (Fin m) (Fin n) (ZMod q) × AliceC χa n m nb × BobC χb n m nb mb =>
      D.run w.1 (kexRun χa χb w.2.1 w.2.2.1 w.2.2.2).1 (kexRun χa χb w.2.1 w.2.2.1 w.2.2.2).2 = true)
  have hR1 : prob (fun w : (kexRed1 χb D).Ω × Matrix (Fin m) (Fin n) (ZMod q) ×
        (Fin n → Fin nb → χa.Ω) × (Fin m → Fin nb → χa.Ω) =>
        (kexRed1 χb D).run w.1 w.2.1 (w.2.1 * χa.mat w.2.2.1 + χa.mat w.2.2.2) = true)
      = 1 / 2 + (prob (fun w : D.Ω × Matrix (Fin m) (Fin n) (ZMod q) × AliceC χa n m nb ×
          BobC χb n m nb mb =>
          D.run w.1 (kexRun χa χb w.2.1 w.2.2.1 w.2.2.2).1
            (kexRun χa χb w.2.1 w.2.2.1 w.2.2.2).2 = true)
        - prob (fun w : D.Ω × Matrix (Fin m) (Fin n) (ZMod q) × AliceC χa n m nb ×
          BobC χb n m nb mb × Key nb mb =>
          D.run w.1 (kexRun χa χb w.2.1 w.2.2.1 w.2.2.2.1).1 w.2.2.2.2 = true)) / 2 := by
    rw [← ha]
    exact hg
  -- second reduction, real world = first reduction, uniform world
  have hR2 : prob (fun w : (kexRed2 D).Ω × Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q) ×
        (Fin m → Fin mb → χb.Ω) × (Fin n ⊕ Fin nb → Fin mb → χb.Ω) =>
        (kexRed2 D).run w.1 w.2.1 (w.2.1 * χb.mat w.2.2.1 + χb.mat w.2.2.2) = true)
      = prob (fun w : (kexRed1 χb D).Ω × Matrix (Fin m) (Fin n) (ZMod q) ×
          Matrix (Fin m) (Fin nb) (ZMod q) => (kexRed1 χb D).run w.1 w.2.1 w.2.2 = true) := by
    refine prob_equiv (e2 D.Ω χb.Ω q n m nb mb) _ _ (fun w => ?_)
    simp only [kexRed2, red2_msg, red2_val]
    exact Iff.rfl
  -- second reduction, uniform world
  have hU2 : prob (fun w : (kexRed2 D).Ω × Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q) ×
        Matrix (Fin n ⊕ Fin nb) (Fin mb) (ZMod q) => (kexRed2 D).run w.1 w.2.1 w.2.2 = true)
      = 1 / 2 := by
    have hg2 := prob_guess'
      (reB D.Ω (Key nb mb) (Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q) ×
        Matrix (Fin n ⊕ Fin nb) (Fin mb) (ZMod q)))
      (fun w => (kexRed2 D).run w.1 w.2.1 w.2.2 = true)
      (fun β v => D.run v.1
        (Matrix.of fun i j => v.2.2.1 (Sum.inl j) i, Matrix.of fun i j => v.2.2.1 (Sum.inr j) i,
          Matrix.of fun i j => v.2.2.2 (Sum.inl j) i,
          hint (Matrix.of fun i j => v.2.2.2 (Sum.inr j) i))
        (if β then bobKey (Matrix.of fun i j => v.2.2.2 (Sum.inr j) i) else v.2.1))
      (fun w => Iff.rfl)
    have heq : prob (fun v : D.Ω × Key nb mb × Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q) ×
          Matrix (Fin n ⊕ Fin nb) (Fin mb) (ZMod q) => D.run v.1
        (Matrix.of fun i j => v.2.2.1 (Sum.inl j) i, Matrix.of fun i j => v.2.2.1 (Sum.inr j) i,
          Matrix.of fun i j => v.2.2.2 (Sum.inl j) i,
          hint (Matrix.of fun i j => v.2.2.2 (Sum.inr j) i))
        (if true then bobKey (Matrix.of fun i j => v.2.2.2 (Sum.inr j) i) else v.2.1) = true)
        = prob (fun v : D.Ω × Key nb mb × Matrix (Fin n ⊕ Fin nb) (Fin m) (ZMod q) ×
          Matrix (Fin n ⊕ Fin nb) (Fin mb) (ZMod q) => D.run v.1
        (Matrix.of fun i j => v.2.2.1 (Sum.inl j) i, Matrix.of fun i j => v.2.2.1 (Sum.inr j) i,
          Matrix.of fun i j => v.2.2.2 (Sum.inl j) i,
          hint (Matrix.of fun i j => v.2.2.2 (Sum.inr j) i))
        (if false then bobKey (Matrix.of fun i j => v.2.2.2 (Sum.inr j) i) else v.2.1) = true) := by
      refine prob_equiv (flipE hq D.Ω n m nb mb) _ _ (fun v => ?_)
      have hh : hint (Matrix.of fun i j =>
            ((flipE hq D.Ω n m nb mb) v).2.2.2 (Sum.inr j) i : Matrix (Fin mb) (Fin nb) (ZMod q))
          = hint (Matrix.of fun i j => v.2.2.2 (Sum.inr j) i) := by
        funext i j
        exact cross_flip hq _ _
      rw [hh]
      exact Iff.rfl
    rw [heq] at hg2
    refine hg2.trans ?_
    ring
  exact fin_lp _ _ _ _ _ _ hR1 hR2 hU2

end CityKEXSol

open CityKEX Matrix in
theorem solution {q : ℕ} [NeZero q] (hq : Even q) (n m nb mb : ℕ) (χa χb : Samp q)
    (D : KEXAdv q n m nb mb) :
    advKEX χa χb D ≤ 2 * advMLWE χa χa (kexRed1 χb D) + 2 * advMLWE χb χb (kexRed2 D) :=
  CityKEXSol.kex_secure' hq n m nb mb χa χb D
