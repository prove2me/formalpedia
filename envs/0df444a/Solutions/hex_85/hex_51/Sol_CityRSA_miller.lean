-- Prove2me | solution 1 for CityRSA.miller
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:26:51.218091+00:00
-- url     : https://prove2.me/submissions/6514e9f2-0a04-4601-a625-04f55e31fdc2

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

-- ===== Basic =====
namespace CityRSA

lemma carmichael_two_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    2 ≤ carmichael p q := by
  unfold carmichael
  have h1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h2 : 1 ≤ q - 1 := by have := hq.two_le; omega
  have hne : p - 1 ≠ 0 := by omega
  have hne' : q - 1 ≠ 0 := by omega
  have hpos : 0 < Nat.lcm (p - 1) (q - 1) := Nat.lcm_pos (by omega) (by omega)
  by_contra h
  have h1' : Nat.lcm (p - 1) (q - 1) = 1 := by omega
  have := Nat.dvd_lcm_left (p - 1) (q - 1)
  have := Nat.dvd_lcm_right (p - 1) (q - 1)
  rw [h1'] at *
  have a : p - 1 = 1 := Nat.dvd_one.mp ‹_›
  have b : q - 1 = 1 := Nat.dvd_one.mp ‹_›
  omega

lemma coprime_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : Nat.Coprime p q :=
  (Nat.coprime_primes hp hq).mpr hpq

lemma one_lt_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : 1 < p * q :=
  Nat.one_lt_mul_iff.mpr ⟨hp.pos, hq.pos, Or.inl hp.one_lt⟩

/-- In `ZMod p`, `m ^ k = m` whenever `p - 1 ∣ k - 1` and `k ≥ 1`. -/
lemma zmodp_pow_eq_self {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) (hdvd : p - 1 ∣ k - 1)
    (m : ZMod p) : m ^ k = m := by
  have := Fact.mk hp
  by_cases hm : m = 0
  · subst hm; exact zero_pow (by omega)
  · obtain ⟨c, hc⟩ := hdvd
    have : k = (p - 1) * c + 1 := by omega
    rw [this, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hm, one_pow, one_mul]

lemma ext_crt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ZMod (p * q)}
    (h1 : (ZMod.chineseRemainder (coprime_pq hp hq hpq) a).1 =
      (ZMod.chineseRemainder (coprime_pq hp hq hpq) b).1)
    (h2 : (ZMod.chineseRemainder (coprime_pq hp hq hpq) a).2 =
      (ZMod.chineseRemainder (coprime_pq hp hq hpq) b).2) : a = b :=
  (ZMod.chineseRemainder (coprime_pq hp hq hpq)).injective (Prod.ext h1 h2)

/-- `m ^ k = m` in `ZMod (p q)` when `k ≡ 1 (mod λ)` and `k ≥ 1`. -/
lemma pow_eq_self {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {k : ℕ} (hk : 1 ≤ k)
    (hmod : carmichael p q ∣ k - 1) (m : ZMod (p * q)) : m ^ k = m := by
  have hp' : p - 1 ∣ k - 1 := (Nat.dvd_lcm_left _ _).trans hmod
  have hq' : q - 1 ∣ k - 1 := (Nat.dvd_lcm_right _ _).trans hmod
  apply ext_crt hp hq hpq
  · rw [map_pow, Prod.pow_fst, zmodp_pow_eq_self hp hk hp']
  · rw [map_pow, Prod.pow_snd, zmodp_pow_eq_self hq hk hq']

lemma modEq_iff_dvd_sub {k L : ℕ} (hk : 1 ≤ k) : k ≡ 1 [MOD L] ↔ L ∣ k - 1 := by
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hk]


/-- A unit `≠ 1` of `ZMod p` killed by `e` when a prime `r` divides `p - 1` and `e`. -/
lemma exists_ne_one_pow_eq_one {p : ℕ} (hp : p.Prime) {r e : ℕ} (hr : r.Prime) (hrp : r ∣ p - 1)
    (hre : r ∣ e) : ∃ u : ZMod p, u ≠ 1 ∧ u ^ e = 1 := by
  have := Fact.mk hp
  have := Fact.mk hr
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) r (by rwa [ZMod.card_units])
  refine ⟨(x : ZMod p), ?_, ?_⟩
  · intro h
    have : x = 1 := Units.val_eq_one.mp h
    rw [this, orderOf_one] at hx
    exact hr.one_lt.ne' hx.symm
  · have : x ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp (hx ▸ hre)
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]

/-- For every unit `u` of `ZMod p`, if `m ^ k = m` for all `m`, then `u ^ (k - 1) = 1`. -/
lemma exponent_dvd_of_pow_eq_self {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ u : (ZMod p)ˣ, (u : ZMod p) ^ k = u) : p - 1 ∣ k - 1 := by
  have := Fact.mk hp
  have hexp : Monoid.exponent (ZMod p)ˣ = p - 1 := by
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← hexp]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro u
  have h1 := h u
  have : (u : ZMod p) ^ (k - 1) * u = 1 * u := by
    rw [← pow_succ, Nat.sub_add_cancel hk, h1, one_mul]
  have h2 : (u : ZMod p) ^ (k - 1) = 1 := mul_right_cancel₀ u.ne_zero this
  exact Units.val_eq_one.mp (by rw [Units.val_pow_eq_pow_val]; exact h2)

end CityRSA

-- ===== Prob =====
namespace CityRSA

open Finset

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext; simp

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

lemma prob_equiv {α β : Type*} [Fintype α] [Fintype β] (f : α ≃ β) (E : β → Prop) :
    prob (fun a => E (f a)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr f]
  congr 1
  exact Fintype.sum_equiv f _ _ (fun _ => rfl)

lemma prob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun w : α × β => E w.1) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have hb : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx : ∀ x : α, (∑ _y : β, if E x then (1:ℝ) else 0) =
      (Fintype.card β : ℝ) * (if E x then 1 else 0) := fun x => by simp
  simp only [hx, Nat.cast_mul]
  rw [← Finset.mul_sum]
  rw [mul_comm (Fintype.card α : ℝ), mul_div_mul_left _ _ hb]

lemma prob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (E : β → Prop) :
    prob (fun w : α × β => E w.2) = prob E := by
  have := prob_equiv (Equiv.prodComm α β) (fun w : β × α => E w.1)
  simp only [Equiv.prodComm_apply, Prod.fst_swap] at this
  rw [this, prob_fst]

/-- Change of variables in the second coordinate, depending on the first. -/
lemma prob_prod_equiv_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β ≃ γ) (E : α × γ → Prop) :
    prob (fun w : α × β => E (w.1, f w.1 w.2)) = prob E := by
  let g : α × β ≃ α × γ :=
    { toFun := fun w => (w.1, f w.1 w.2)
      invFun := fun w => (w.1, (f w.1).symm w.2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  exact prob_equiv g E

lemma prob_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
  rw [div_eq_one_iff_eq this]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
  · simp
  · intro w _; by_cases h : E w <;> simp [h]

lemma prob_pi_all {α : Type*} [Fintype α] (t : ℕ) (E : α → Prop) :
    prob (fun w : Fin t → α => ∀ i, E (w i)) = (prob E) ^ t := by
  classical
  have hc : (Finset.univ.filter (fun w : Fin t → α => ∀ i, E (w i))).card =
      (Finset.univ.filter E).card ^ t := by
    have h1 : (Finset.univ.filter (fun w : Fin t → α => ∀ i, E (w i))) =
        Fintype.piFinset (fun _ => Finset.univ.filter E) := by
      ext w; simp [Fintype.mem_piFinset]
    rw [h1, Fintype.card_piFinset]; simp
  rw [prob_eq_sum, prob_eq_sum, Finset.sum_boole, Finset.sum_boole, Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, Nat.cast_pow]
  congr 1
  rw [← Nat.cast_pow, ← hc]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

end CityRSA

-- ===== Prob2 =====
namespace CityRSA

open Finset

lemma prob_prod_eq_avg {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / (Fintype.card α : ℝ) := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [prob_eq_sum]
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card β : ℝ)]

lemma prob_prod_ge {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (W : α → Prop)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ a, W a → c ≤ prob (fun b => E (a, b))) :
    c * prob W ≤ prob E := by
  classical
  rw [prob_prod_eq_avg, prob_eq_sum, mul_div_assoc', Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a _
  by_cases hW : W a
  · simp only [hW, if_true, mul_one]; exact h a hW
  · simp only [hW, if_false, mul_zero]; exact prob_nonneg _

lemma prob_pi_forall {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (P : ι → α → Prop) :
    prob (fun w : ι → α => ∀ i, P i (w i)) = ∏ i, prob (P i) := by
  classical
  have hc : (Finset.univ.filter (fun w : ι → α => ∀ i, P i (w i))).card =
      ∏ i, (Finset.univ.filter (P i)).card := by
    have h1 : (Finset.univ.filter (fun w : ι → α => ∀ i, P i (w i))) =
        Fintype.piFinset (fun i => Finset.univ.filter (P i)) := by
      ext w; simp [Fintype.mem_piFinset]
    rw [h1, Fintype.card_piFinset]
  rw [prob_eq_sum, Finset.sum_boole, Fintype.card_pi]
  simp only [prob_eq_sum, Finset.sum_boole]
  rw [Finset.prod_div_distrib]
  push_cast
  congr 1
  rw [← Nat.cast_prod]
  exact_mod_cast hc

end CityRSA

-- ===== KeyL =====
namespace CityRSA

instance Key.fact_one_lt (k : Key) : Fact (1 < k.n) := ⟨one_lt_pq k.hp k.hq⟩

lemma Key.ed_pos (k : Key) : 1 ≤ k.e * k.d := by
  have hL := carmichael_two_le k.hp k.hq k.hpq
  by_contra h0
  have h0' : k.e * k.d = 0 := by omega
  have := k.hed
  rw [h0'] at this
  have := Nat.ModEq.symm this
  rw [Nat.modEq_zero_iff_dvd] at this
  have := Nat.le_of_dvd one_pos this
  omega

lemma Key.e_pos (k : Key) : 1 ≤ k.e := by
  have := k.ed_pos
  rcases Nat.eq_zero_or_pos k.e with h | h
  · rw [h, zero_mul] at this; omega
  · exact h

lemma Key.pow_ed (k : Key) (m : ZMod k.n) : (m ^ k.e) ^ k.d = m := by
  rw [← pow_mul]
  exact pow_eq_self k.hp k.hq k.hpq k.ed_pos ((modEq_iff_dvd_sub k.ed_pos).mp k.hed) m

lemma Key.upow_ed (k : Key) (u : (ZMod k.n)ˣ) : (u ^ k.e) ^ k.d = u := by
  ext; push_cast; exact k.pow_ed u

lemma Key.upow_de (k : Key) (u : (ZMod k.n)ˣ) : (u ^ k.d) ^ k.e = u := by
  rw [← pow_mul, mul_comm, pow_mul]; exact k.upow_ed u

/-- `u ↦ u ^ e` as a permutation of the units. -/
def Key.powEquiv (k : Key) : (ZMod k.n)ˣ ≃ (ZMod k.n)ˣ where
  toFun u := u ^ k.e
  invFun u := u ^ k.d
  left_inv u := k.upow_ed u
  right_inv u := k.upow_de u

lemma Key.unit_ne_zero (k : Key) (u : (ZMod k.n)ˣ) : (u : ZMod k.n) ≠ 0 := u.ne_zero

lemma Key.zero_pow_ne_unit (k : Key) (u : (ZMod k.n)ˣ) : (0 : ZMod k.n) ^ k.e ≠ u := by
  rw [zero_pow (by have := k.e_pos; omega)]
  exact (k.unit_ne_zero u).symm

end CityRSA

-- ===== Correct =====
namespace CityRSA

theorem correct_iff' (p q e d : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (∀ m : ZMod (p * q), rsaDec (p * q) d (rsaEnc (p * q) e m) = m) ↔
      e * d ≡ 1 [MOD carmichael p q] := by
  simp only [rsaDec, rsaEnc, ← pow_mul]
  have hL := carmichael_two_le hp hq hpq
  constructor
  · intro h
    have hk : 1 ≤ e * d := by
      by_contra h0
      have h0' : e * d = 0 := by omega
      have := h 0
      rw [h0', pow_zero] at this
      have : ((1 : ℕ) : ZMod (p * q)) = ((0 : ℕ) : ZMod (p * q)) := by simpa using this
      rw [ZMod.natCast_eq_natCast_iff'] at this
      have h1 := one_lt_pq hp hq
      rw [Nat.mod_eq_of_lt h1, Nat.zero_mod] at this
      exact one_ne_zero this
    rw [modEq_iff_dvd_sub hk]
    have hcrt := ZMod.chineseRemainder (coprime_pq hp hq hpq)
    apply Nat.lcm_dvd
    · apply exponent_dvd_of_pow_eq_self hp hk
      intro u
      have := h ((ZMod.chineseRemainder (coprime_pq hp hq hpq)).symm ((u : ZMod p), 1))
      have := congrArg (fun z => (ZMod.chineseRemainder (coprime_pq hp hq hpq) z).1) this
      simpa [map_pow] using this
    · apply exponent_dvd_of_pow_eq_self hq hk
      intro u
      have := h ((ZMod.chineseRemainder (coprime_pq hp hq hpq)).symm (1, (u : ZMod q)))
      have := congrArg (fun z => (ZMod.chineseRemainder (coprime_pq hp hq hpq) z).2) this
      simpa [map_pow] using this
  · intro h m
    have hk : 1 ≤ e * d := by
      by_contra h0
      have h0' : e * d = 0 := by omega
      rw [h0'] at h
      have := Nat.ModEq.symm h
      rw [Nat.modEq_zero_iff_dvd] at this
      have := Nat.le_of_dvd one_pos this
      omega
    exact pow_eq_self hp hq hpq hk ((modEq_iff_dvd_sub hk).mp h) m

theorem perm_iff' (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Function.Bijective (rsaEnc (p * q) e) ↔ Nat.Coprime e (carmichael p q) := by
  have hL := carmichael_two_le hp hq hpq
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hL0 : NeZero (carmichael p q) := ⟨by omega⟩
  constructor
  · intro hb
    by_contra hc
    set r := (Nat.gcd e (carmichael p q)).minFac
    have hr : r.Prime := Nat.minFac_prime hc
    have hre : r ∣ e := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hrL : r ∣ carmichael p q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hrprod : r ∣ (p - 1) * (q - 1) := hrL.trans (Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul hr).mp hrprod with h1 | h1
    · obtain ⟨u, hu1, hue⟩ := exists_ne_one_pow_eq_one hp hr h1 hre
      let m := (ZMod.chineseRemainder (coprime_pq hp hq hpq)).symm (u, 1)
      have : rsaEnc (p * q) e m = rsaEnc (p * q) e 1 := by
        apply ext_crt hp hq hpq <;> simp [rsaEnc, m, map_pow, hue]
      have := hb.1 this
      apply hu1
      have := congrArg (fun z => (ZMod.chineseRemainder (coprime_pq hp hq hpq) z).1) this
      simpa [m] using this
    · obtain ⟨u, hu1, hue⟩ := exists_ne_one_pow_eq_one hq hr h1 hre
      let m := (ZMod.chineseRemainder (coprime_pq hp hq hpq)).symm (1, u)
      have : rsaEnc (p * q) e m = rsaEnc (p * q) e 1 := by
        apply ext_crt hp hq hpq <;> simp [rsaEnc, m, map_pow, hue]
      have := hb.1 this
      apply hu1
      have := congrArg (fun z => (ZMod.chineseRemainder (coprime_pq hp hq hpq) z).2) this
      simpa [m] using this
  · intro hc
    set d := ((e : ZMod (carmichael p q))⁻¹).val
    have hed : ((e * d : ℕ) : ZMod (carmichael p q)) = ((1 : ℕ) : ZMod (carmichael p q)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
      exact ZMod.coe_mul_inv_eq_one e hc
    rw [ZMod.natCast_eq_natCast_iff] at hed
    have hcor := (correct_iff' p q e d hp hq hpq).mpr hed
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have := congrArg (rsaDec (p * q) d) hab
    rwa [hcor, hcor] at this

end CityRSA

-- ===== Phi =====
namespace CityRSA

theorem phi_factor' (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    factorFromPhi (p * q) (Nat.totient (p * q)) = (p, q) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, q = a + 1 + t := ⟨q - (a + 1), by omega⟩
  simp only [factorFromPhi, Nat.add_sub_cancel]
  have h1 : (a + 1) * (a + 1 + t) + 1 - a * (a + t) = 2 * a + t + 2 := by
    apply Nat.sub_eq_of_eq_add; ring
  have hs : a + 1 + t - 1 = a + t := by omega
  rw [hs, h1]
  have h2 : (2 * a + t + 2) ^ 2 - 4 * ((a + 1) * (a + 1 + t)) = t * t := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [h2, Nat.sqrt_eq]
  ext
  · show (2 * a + t + 2 - t) / 2 = a + 1; omega
  · show (2 * a + t + 2 + t) / 2 = a + 1 + t; omega

end CityRSA

-- ===== Rsr =====
namespace CityRSA

/-- The canonical event: `A` inverts a uniform unit `z`. -/
lemma advRSA_eq (k : Key) (A : Inv k.n) :
    advRSA k A = prob (fun w : A.Ω × (ZMod k.n)ˣ =>
      (A.run w.1 k.e (w.2 : ZMod k.n)) ^ k.e = (w.2 : ZMod k.n)) := by
  unfold advRSA
  have := prob_prod_equiv_snd (fun _ : A.Ω => k.powEquiv)
    (fun w : A.Ω × (ZMod k.n)ˣ => (A.run w.1 k.e (w.2 : ZMod k.n)) ^ k.e = (w.2 : ZMod k.n))
  simpa [Key.powEquiv] using this

lemma rsr_event (k : Key) (a : ZMod k.n) (y r : (ZMod k.n)ˣ) :
    (a * ((r⁻¹ : (ZMod k.n)ˣ) : ZMod k.n)) ^ k.e = (y : ZMod k.n) ↔
      a ^ k.e = ((y * r ^ k.e : (ZMod k.n)ˣ) : ZMod k.n) := by
  rw [mul_pow, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv_eq_iff_eq_mul]
  push_cast; rfl

theorem rsr' (k : Key) (A : Inv k.n) (y : (ZMod k.n)ˣ) :
    succOn k (rsrRed A) y = advRSA k A := by
  rw [advRSA_eq]
  unfold succOn rsrRed
  simp only
  have := prob_prod_equiv_snd (fun _ : A.Ω => k.powEquiv.trans (Equiv.mulLeft y))
    (fun w : A.Ω × (ZMod k.n)ˣ => (A.run w.1 k.e (w.2 : ZMod k.n)) ^ k.e = (w.2 : ZMod k.n))
  rw [← this]
  apply prob_congr
  intro w
  rw [rsr_event]
  simp [Key.powEquiv]

end CityRSA

-- ===== Amp =====
namespace CityRSA

lemma find_getD_iff {α : Type*} [Zero α] (l : List α) (P : α → Prop) [DecidablePred P]
    (h0 : ¬ P 0) : P ((l.find? (fun x => decide (P x))).getD 0) ↔ ∃ x ∈ l, P x := by
  constructor
  · intro h
    cases hf : l.find? (fun x => decide (P x)) with
    | none => rw [hf] at h; exact absurd h h0
    | some x =>
      exact ⟨x, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  · rintro ⟨x, hx, hPx⟩
    cases hf : l.find? (fun x => decide (P x)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simpa using hPx) (hf x hx)
    | some z => simpa using List.find?_some hf

theorem amplify' (k : Key) (A : Inv k.n) (t : ℕ) (y : (ZMod k.n)ˣ) :
    succOn k (ampRed t A) y = 1 - (1 - advRSA k A) ^ t := by
  unfold succOn
  set R := rsrRed A with hR
  show prob (fun w : Fin t → R.Ω =>
      ((((List.finRange t).map (fun i => R.run (w i) k.e (y : ZMod k.n))).find?
        (fun x => decide (x ^ k.e = (y : ZMod k.n)))).getD 0) ^ k.e = (y : ZMod k.n)) = _
  have hev : ∀ w : Fin t → R.Ω,
      (((((List.finRange t).map (fun i => R.run (w i) k.e (y : ZMod k.n))).find?
        (fun x => decide (x ^ k.e = (y : ZMod k.n)))).getD 0) ^ k.e = (y : ZMod k.n))
      ↔ ¬ ∀ i, ¬ (R.run (w i) k.e (y : ZMod k.n)) ^ k.e = (y : ZMod k.n) := by
    intro w
    rw [find_getD_iff _ (fun x => x ^ k.e = (y : ZMod k.n)) (k.zero_pow_ne_unit y)]
    simp
  rw [prob_congr hev, prob_compl]
  have := prob_pi_all (α := R.Ω) t
    (fun w => ¬ (R.run w k.e (y : ZMod k.n)) ^ k.e = (y : ZMod k.n))
  rw [this, prob_compl]
  have h2 := rsr' k A y
  unfold succOn at h2
  rw [h2]

end CityRSA

-- ===== Fac =====
namespace CityRSA

lemma factor_cases {p q g : ℕ} (hp : p.Prime) (hq : q.Prime) (h : IsNontrivialFactor (p * q) g) :
    g = p ∨ g = q := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp h3
  rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;> rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
  · simp at h1
  · right; simp
  · left; simp
  · simp at h2

lemma inv_exp_modEq {e L d : ℕ} (hL : 2 ≤ L) (hed : e * d ≡ 1 [MOD L]) :
    e * ((e : ZMod L)⁻¹).val ≡ 1 [MOD L] := by
  have : NeZero L := ⟨by omega⟩
  have hu : IsUnit (e : ZMod L) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hed
    push_cast at h
    exact isUnit_iff_exists_inv.mpr ⟨_, h⟩
  have hc : Nat.Coprime e L := (ZMod.isUnit_iff_coprime e L).mp hu
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
  exact ZMod.coe_mul_inv_eq_one e hc

theorem fac_red' (k : Key) (F : Fac k.n) : advRSA k (facRed F) = advFAC k F := by
  unfold advRSA advFAC
  rw [← prob_fst (β := (ZMod k.n)ˣ) (fun ω => IsNontrivialFactor k.n (F.run ω))]
  apply prob_congr
  rintro ⟨ω, x⟩
  simp only [facRed]
  have hL := carmichael_two_le k.hp k.hq k.hpq
  by_cases hg : IsNontrivialFactor k.n (F.run ω)
  · have hg' : 1 < F.run ω ∧ F.run ω < k.n ∧ F.run ω ∣ k.n := hg
    rw [if_pos hg']
    simp only [hg, iff_true]
    have hLeq : Nat.lcm (F.run ω - 1) (k.n / F.run ω - 1) = carmichael k.p k.q := by
      rcases factor_cases k.hp k.hq hg with h | h
      · rw [h, Key.n, Nat.mul_div_cancel_left _ k.hp.pos]; rfl
      · rw [h, Key.n, Nat.mul_div_cancel _ k.hq.pos]; exact Nat.lcm_comm _ _
    rw [hLeq]
    set d' := ((k.e : ZMod (carmichael k.p k.q))⁻¹).val
    have hm := inv_exp_modEq hL k.hed
    have hpos : 1 ≤ k.e * d' := by
      by_contra h0
      have h0' : k.e * d' = 0 := by omega
      rw [h0'] at hm
      have := Nat.ModEq.symm hm
      rw [Nat.modEq_zero_iff_dvd] at this
      have := Nat.le_of_dvd one_pos this
      omega
    rw [← pow_mul, mul_comm d']
    exact pow_eq_self k.hp k.hq k.hpq hpos ((modEq_iff_dvd_sub hpos).mp hm) _
  · have hg' : ¬ (1 < F.run ω ∧ F.run ω < k.n ∧ F.run ω ∣ k.n) := hg
    rw [if_neg hg']
    simp only [hg, iff_false]
    have := k.zero_pow_ne_unit (x ^ k.e)
    push_cast at this
    exact this

end CityRSA

-- ===== Bit =====
namespace CityRSA

open Finset

theorem bit_pke' (k : Key) (h : ZMod k.n → Bool) :
    (∀ (x : (ZMod k.n)ˣ) (b : Bool), bitDec k.d h (bitEnc k.e h x b) = b) ∧
      ∀ D : CPAAdv k.n, advCPA k h D = 2 * advHC k h (cpaRed D) := by
  refine ⟨fun x b => ?_, fun D => ?_⟩
  · simp only [bitDec, bitEnc, k.pow_ed]
    cases h x <;> cases b <;> rfl
  classical
  set U := (ZMod k.n)ˣ
  let I : D.Ω → U → Bool → ℝ := fun ω x c =>
    if D.guess ω k.e ((x : ZMod k.n) ^ k.e, c) = true then 1 else 0
  set N : ℝ := (Fintype.card D.Ω : ℝ) * (Fintype.card U : ℝ)
  have hN : N ≠ 0 := by
    have h1 : (Fintype.card D.Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h2 : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact mul_ne_zero h1 h2
  have hP : ∀ b : Bool, prob (fun w : D.Ω × U => D.guess w.1 k.e (bitEnc k.e h w.2 b) = true)
      = (∑ ω, ∑ x, I ω x (xor (h x) b)) / N := by
    intro b
    rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
    simp only [I, bitEnc, N, Nat.cast_mul]
    congr 1
  have hQ : prob (fun w : (cpaRed D).Ω × U =>
      (cpaRed D).guess w.1 k.e ((w.2 : ZMod k.n) ^ k.e) = h w.2) =
      (∑ ω, ∑ x, (1 - I ω x (h x) + I ω x (!h x))) / (2 * N) := by
    change prob (fun w : (D.Ω × Bool) × U =>
      xor w.1.2 (D.guess w.1.1 k.e ((w.2 : ZMod k.n) ^ k.e, w.1.2)) = h w.2) = _
    rw [prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_prod,
      Fintype.sum_prod_type]
    simp only [Fintype.card_bool]
    have : ∀ ω : D.Ω, (∑ c : Bool, ∑ x : U,
        if xor c (D.guess ω k.e ((x : ZMod k.n) ^ k.e, c)) = h x then (1 : ℝ) else 0) =
        ∑ x, (1 - I ω x (h x) + I ω x (!h x)) := by
      intro ω
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_bool]
      simp only [I]
      cases hx : h x <;> cases h1 : D.guess ω k.e ((x : ZMod k.n) ^ k.e, true) <;>
        cases h0 : D.guess ω k.e ((x : ZMod k.n) ^ k.e, false) <;> simp [hx, h1, h0] <;> norm_num
    rw [Finset.sum_congr rfl (fun ω _ => this ω)]
    congr 1
    simp only [N]; push_cast; ring
  unfold advCPA advHC
  rw [hQ, hP false, hP true]
  simp only [Bool.xor_false, Bool.xor_true]
  have hsum : (∑ ω, ∑ x, (1 - I ω x (h x) + I ω x (!h x))) =
      N - (∑ ω, ∑ x, I ω x (h x)) + (∑ ω, ∑ x, I ω x (!h x)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, N]
  rw [hsum]
  set A := ∑ ω, ∑ x, I ω x (h x)
  set B := ∑ ω, ∑ x, I ω x (!h x)
  have : (N - A + B) / (2 * N) - 1 / 2 = -((A / N - B / N) / 2) := by
    field_simp; ring
  rw [this, abs_neg, abs_div, abs_two]
  ring

end CityRSA

-- ===== Hastad =====
namespace CityRSA

lemma crt2_spec {a n b m : ℕ} (hn : 0 < n) (hm : 0 < m) (hc : Nat.Coprime n m) :
    crt2 a n b m < n * m ∧ crt2 a n b m ≡ a [MOD n] ∧ crt2 a n b m ≡ b [MOD m] := by
  have hnm : (0 : ℤ) < ((n * m : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hn hm
  set X : ℤ := (a : ℤ) * m * Nat.gcdB n m + (b : ℤ) * n * Nat.gcdA n m
  have hcast : ((crt2 a n b m : ℕ) : ℤ) = X % ((n * m : ℕ) : ℤ) := by
    unfold crt2; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hnm.ne')
  have hb : (1 : ℤ) = n * Nat.gcdA n m + m * Nat.gcdB n m := by
    have := Nat.gcd_eq_gcd_ab n m; rw [hc] at this; exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · have : ((crt2 a n b m : ℕ) : ℤ) < ((n * m : ℕ) : ℤ) := by
      rw [hcast]; exact Int.emod_lt_of_pos _ hnm
    exact_mod_cast this
  · rw [← Int.natCast_modEq_iff, Int.ModEq, hcast, Nat.cast_mul,
      Int.emod_emod_of_dvd _ (Dvd.intro _ rfl)]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have : X - a = n * (Nat.gcdA n m * (b - a)) := by
      simp only [X]; linear_combination (-(a : ℤ)) * hb
    rw [this, Int.mul_emod_right]
  · rw [← Int.natCast_modEq_iff, Int.ModEq, hcast, Nat.cast_mul,
      Int.emod_emod_of_dvd _ (Dvd.intro_left _ rfl)]
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have : X - b = m * (Nat.gcdB n m * (a - b)) := by
      simp only [X]; linear_combination (-(b : ℤ)) * hb
    rw [this, Int.mul_emod_right]


lemma crtList_snd (l : List (ℕ × ℕ)) : (crtList l).2 = (l.map Prod.snd).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [crtList, ih]

lemma coprime_prod_of_pairwise {n : ℕ} (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, Nat.Coprime n p.2) :
    Nat.Coprime n (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.Coprime.mul_right (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))

lemma crtList_eq (l : List (ℕ × ℕ)) (hpos : ∀ p ∈ l, 0 < p.2)
    (hcop : l.Pairwise (fun a b => Nat.Coprime a.2 b.2)) (y : ℕ)
    (hy : ∀ p ∈ l, y ≡ p.1 [MOD p.2]) : (crtList l).1 = y % (l.map Prod.snd).prod := by
  induction l with
  | nil => simp [crtList, Nat.mod_one]
  | cons a l ih =>
    obtain ⟨c, n⟩ := a
    rw [List.pairwise_cons] at hcop
    have ih' := ih (fun p hp => hpos p (by simp [hp])) hcop.2 (fun p hp => hy p (by simp [hp]))
    have hn : 0 < n := hpos (c, n) (by simp)
    have hN : 0 < (l.map Prod.snd).prod := by
      apply List.prod_pos; intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hpos p (by simp [hp])
    have hco : Nat.Coprime n (l.map Prod.snd).prod :=
      coprime_prod_of_pairwise l (fun p hp => hcop.1 p hp)
    simp only [crtList, List.map_cons, List.prod_cons]
    rw [crtList_snd, ih']
    obtain ⟨h1, h2, h3⟩ := crt2_spec (a := c) (b := y % (l.map Prod.snd).prod) hn hN hco
    have hyc : y ≡ c [MOD n] := hy (c, n) (by simp)
    have key : crt2 c n (y % (l.map Prod.snd).prod) (l.map Prod.snd).prod ≡ y
        [MOD n * (l.map Prod.snd).prod] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hco]
      exact ⟨h2.trans hyc.symm, h3.trans (Nat.mod_modEq _ _)⟩
    rw [← Nat.mod_eq_of_lt h1]
    exact key

lemma iroot_pow (e m : ℕ) (he : 0 < e) : iroot e (m ^ e) = m := by
  unfold iroot
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => le_refl _, ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact Nat.le_self_pow he.ne' m
  · intro x hx _ hle
    exact absurd hle (not_le.mpr (Nat.pow_lt_pow_left hx he.ne'))

theorem hastad_attack' (e m : ℕ) (he : 0 < e) (ns : Fin e → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (ns i) (ns j))) (hm : ∀ i, m < ns i) :
    hastad e ((List.finRange e).map
      (fun i => ((rsaEnc (ns i) e (m : ZMod (ns i))).val, ns i))) = m := by
  set l := (List.finRange e).map (fun i => ((rsaEnc (ns i) e (m : ZMod (ns i))).val, ns i))
  have hval : ∀ i, (rsaEnc (ns i) e (m : ZMod (ns i))).val = m ^ e % ns i := by
    intro i; unfold rsaEnc; rw [← Nat.cast_pow, ZMod.val_natCast]
  have hprod : (l.map Prod.snd).prod = ∏ i, ns i := by
    simp only [l, List.map_map]
    rw [← List.ofFn_eq_map, List.prod_ofFn]
    rfl
  have hlt : m ^ e < (l.map Prod.snd).prod := by
    rw [hprod]
    calc m ^ e < (m + 1) ^ e := Nat.pow_lt_pow_left (Nat.lt_succ_self m) he.ne'
      _ = ∏ _i : Fin e, (m + 1) := by simp
      _ ≤ ∏ i, ns i := Finset.prod_le_prod' (fun i _ => hm i)
  unfold hastad
  rw [crtList_eq l ?_ ?_ (m ^ e) ?_, Nat.mod_eq_of_lt hlt, iroot_pow e m he]
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact lt_of_le_of_lt (Nat.zero_le _) (hm i)
  · simp only [l]
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange e).imp (fun hij => hcop (ne_of_lt hij))
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp only [hval]
    exact (Nat.mod_modEq _ _).symm

end CityRSA

-- ===== Miller1 =====
namespace CityRSA

variable {p q : ℕ}

lemma crt_fst (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (z : ZMod (p * q)) :
    (ZMod.chineseRemainder (coprime_pq hp hq hpq) z).1 = ((z.val : ℕ) : ZMod p) := by
  show (ZMod.cast z : ZMod p × ZMod q).1 = _
  rw [Prod.fst_zmod_cast]
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  exact ZMod.cast_eq_val z

lemma crt_snd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (z : ZMod (p * q)) :
    (ZMod.chineseRemainder (coprime_pq hp hq hpq) z).2 = ((z.val : ℕ) : ZMod q) := by
  show (ZMod.cast z : ZMod p × ZMod q).2 = _
  rw [Prod.snd_zmod_cast]
  haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  exact ZMod.cast_eq_val z

lemma sq_eq_one_field {p : ℕ} (hp : p.Prime) (x : ZMod p) (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have := Fact.mk hp
  have : (x - 1) * (x + 1) = 0 := by ring_nf; rw [h]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h1

lemma neg_one_ne_one_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  exact ZMod.neg_one_ne_one

lemma neg_two_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (-1 - 1 : ZMod p) ≠ 0 := by
  intro h
  apply neg_one_ne_one_of_odd hp hp2
  exact sub_eq_zero.mp h

lemma nontriv_of_dvd (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {g : ℕ} (hg : g ∣ p * q)
    (hpg : p ∣ g) (hqg : ¬ q ∣ g) : IsNontrivialFactor (p * q) g := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hg
  rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
  · rw [mul_one] at hpg ⊢
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl
    · exact absurd (Nat.le_of_dvd one_pos hpg) (by have := hp.two_le; omega)
    · refine ⟨hp.one_lt, ?_, dvd_mul_right _ _⟩
      have := hq.two_le; have := hp.pos; nlinarith
  · exact absurd (dvd_mul_left _ _) hqg

lemma split_of_sqrt (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (x : ZMod (p * q)) (hx2 : x ^ 2 = 1) (h1 : x ≠ 1) (hm1 : x ≠ -1) :
    IsNontrivialFactor (p * q) (Nat.gcd (x - 1).val (p * q)) := by
  set C := ZMod.chineseRemainder (coprime_pq hp hq hpq)
  have hxp : (C x).1 ^ 2 = 1 := by rw [← Prod.pow_fst, ← map_pow, hx2, map_one]; rfl
  have hxq : (C x).2 ^ 2 = 1 := by rw [← Prod.pow_snd, ← map_pow, hx2, map_one]; rfl
  have hvp : ((x - 1).val : ZMod p) = (C x).1 - 1 := by
    rw [← crt_fst hp hq hpq, map_sub, map_one]; rfl
  have hvq : ((x - 1).val : ZMod q) = (C x).2 - 1 := by
    rw [← crt_snd hp hq hpq, map_sub, map_one]; rfl
  have hg := Nat.gcd_dvd_right (x - 1).val (p * q)
  have hx1 := h1; have hxm := hm1
  generalize (x - 1).val = v at hvp hvq hg ⊢
  rcases sq_eq_one_field hp _ hxp with ha | ha <;> rcases sq_eq_one_field hq _ hxq with hb | hb
  · exact absurd (ext_crt hp hq hpq (by rw [ha, map_one]; rfl) (by rw [hb, map_one]; rfl)) h1
  · apply nontriv_of_dvd hp hq hpq hg
    · apply Nat.dvd_gcd _ (dvd_mul_right _ _)
      rw [← ZMod.natCast_eq_zero_iff, hvp, ha, sub_self]
    · intro hd
      have := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (Nat.gcd_dvd_left _ _))
      rw [hvq, hb] at this
      exact neg_two_ne_zero hq hq2 this
  · have hg' : Nat.gcd v (p * q) ∣ q * p := by rwa [mul_comm q p]
    have := nontriv_of_dvd hq hp hpq.symm hg' ?_ ?_
    · rwa [mul_comm q p] at this
    · apply Nat.dvd_gcd _ (dvd_mul_left _ _)
      rw [← ZMod.natCast_eq_zero_iff, hvq, hb, sub_self]
    · intro hd
      have := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (Nat.gcd_dvd_left _ _))
      rw [hvp, ha] at this
      exact neg_two_ne_zero hp hp2 this
  · exact absurd (ext_crt hp hq hpq (by rw [ha, map_neg, map_one]; rfl)
      (by rw [hb, map_neg, map_one]; rfl)) hm1

end CityRSA

-- ===== Miller2 =====
namespace CityRSA

variable {p q : ℕ}

/-- The subgroup of units `a` with `a ^ m = ±1`. -/
def pmSub (n m : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {a | ((a : ZMod n)) ^ m = 1 ∨ ((a : ZMod n)) ^ m = -1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul, mul_pow] at *
    rcases ha with h | h <;> rcases hb with h' | h' <;> simp [h, h']
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have hm : ((a : ZMod n)) ^ m * ((a⁻¹ : (ZMod n)ˣ) : ZMod n) ^ m = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    rcases ha with h | h
    · left; rw [h, one_mul] at hm; exact hm
    · right; rw [h] at hm
      have := congrArg (fun z => -z) hm
      simp only [neg_mul, one_mul, neg_neg] at this
      exact this

lemma card_le_half_of_ne_top {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (hH : H ≠ ⊤) :
    2 * Nat.card H ≤ Nat.card G := by
  rw [← H.index_mul_card]
  have h1 : H.index ≠ 1 := fun h => hH (Subgroup.index_eq_one.mp h)
  have h0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  apply Nat.mul_le_mul_right
  omega

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w hw => by simp at hw ⊢; exact h w hw)

lemma prob_mem_subgroup {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    prob (fun a : G => a ∈ H) = (Nat.card H : ℝ) / (Nat.card G : ℝ) := by
  classical
  unfold prob
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]


/-- Units have `a ^ k = 1` for every positive multiple `k` of `λ`. -/
lemma unit_pow_lambda (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {k : ℕ}
    (hdvd : carmichael p q ∣ k) (a : (ZMod (p * q))ˣ) : (a : ZMod (p * q)) ^ k = 1 := by
  have h := pow_eq_self hp hq hpq (k := k + 1) (by omega) (by simpa using hdvd) (a : ZMod (p * q))
  rw [pow_succ] at h
  have : (a : ZMod (p * q)) ^ k * a = 1 * a := by rw [one_mul]; exact h
  exact (Units.mul_left_inj a).mp this

theorem miller' (p q : ℕ) [NeZero (p * q)] (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (k : ℕ) (hk : 0 < k) (hdvd : carmichael p q ∣ k) :
    (1 : ℝ) / 2 ≤
      prob (fun a : (ZMod (p * q))ˣ => IsNontrivialFactor (p * q) (millerSplit (p * q) k a)) := by
  classical
  set n := p * q with hn
  set s := k.factorization 2 with hs
  set t := k / 2 ^ s with ht
  have hkst : 2 ^ s * t = k := Nat.ordProj_mul_ordCompl_eq_self k 2
  have htodd : Odd t := by
    have := Nat.coprime_ordCompl (n := k) Nat.prime_two hk.ne'
    rw [Nat.coprime_two_left] at this
    exact this
  have h2k : 2 ∣ k := by
    have hp1 : 2 ∣ p - 1 := by
      rcases hp.eq_two_or_odd' with h | h
      · exact absurd h hp2
      · obtain ⟨r, hr⟩ := h; exact ⟨r, by omega⟩
    exact hp1.trans ((Nat.dvd_lcm_left _ _).trans hdvd)
  have hs1 : 0 < s := Nat.prime_two.factorization_pos_of_dvd hk.ne' h2k
  -- x i
  let x : (ZMod n)ˣ → ℕ → ZMod n := fun a i => (a : ZMod n) ^ (2 ^ i * t)
  have hxs : ∀ a, x a s = 1 := fun a => by
    show (a : ZMod n) ^ (2 ^ s * t) = 1
    rw [hkst]; exact unit_pow_lambda hp hq hpq hdvd a
  have hxsucc : ∀ a i, x a (i + 1) = (x a i) ^ 2 := fun a i => by
    show (a : ZMod n) ^ (2 ^ (i + 1) * t) = ((a : ZMod n) ^ (2 ^ i * t)) ^ 2
    rw [← pow_mul]; congr 1; ring
  have hxge : ∀ a i, s ≤ i → x a i = 1 := by
    intro a i hi
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction c with
    | zero => simpa using hxs a
    | succ c ih => rw [← add_assoc, hxsucc, ih (by omega), one_pow]
  -- maximal j
  let J := (Finset.range s).filter (fun i => ∃ b : (ZMod n)ˣ, x b i = -1)
  have h0J : 0 ∈ J := by
    simp only [J, Finset.mem_filter, Finset.mem_range]
    refine ⟨hs1, -1, ?_⟩
    show ((-1 : (ZMod n)ˣ) : ZMod n) ^ (2 ^ 0 * t) = -1
    simp [htodd.neg_one_pow]
  have hJne : J.Nonempty := ⟨0, h0J⟩
  set j := J.max' hJne with hj
  have hjJ : j ∈ J := J.max'_mem hJne
  have hjs : j < s := by simp only [J, Finset.mem_filter, Finset.mem_range] at hjJ; exact hjJ.1
  obtain ⟨b, hb⟩ : ∃ b : (ZMod n)ˣ, x b j = -1 := by
    simp only [J, Finset.mem_filter] at hjJ; exact hjJ.2
  have hjmax : ∀ i < s, ∀ a : (ZMod n)ˣ, x a i = -1 → i ≤ j := by
    intro i hi a ha
    exact J.le_max' i (by simp only [J, Finset.mem_filter, Finset.mem_range]; exact ⟨hi, a, ha⟩)
  set H := pmSub n (2 ^ j * t)
  -- success outside H
  have hsucc : ∀ a : (ZMod n)ˣ, a ∉ H → IsNontrivialFactor n (millerSplit n k a) := by
    intro a ha
    have ha' : x a j ≠ 1 ∧ x a j ≠ -1 := by
      constructor <;> intro h <;> apply ha <;> simp [H, pmSub, x] at h ⊢ <;> simp [h]
    let S' := (Finset.range s).filter (fun i => j ≤ i ∧ x a (i + 1) = 1)
    have hS'ne : S'.Nonempty := ⟨s - 1, by
      simp only [S', Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, ?_⟩
      rw [Nat.sub_add_cancel hs1]; exact hxs a⟩
    set i0 := S'.min' hS'ne
    have hi0 : i0 ∈ S' := S'.min'_mem hS'ne
    simp only [S', Finset.mem_filter, Finset.mem_range] at hi0
    obtain ⟨hi0s, hji0, hx1⟩ := hi0
    have hne_m1 : x a i0 ≠ -1 := by
      intro h
      have := hjmax i0 hi0s a h
      have : i0 = j := le_antisymm this hji0
      rw [this] at h; exact ha'.2 h
    have hne_1 : x a i0 ≠ 1 := by
      intro h
      rcases Nat.eq_or_lt_of_le hji0 with h' | h'
      · rw [← h'] at h; exact ha'.1 h
      · have hmem : i0 - 1 ∈ S' := by
          simp only [S', Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, by omega, ?_⟩
          rw [Nat.sub_add_cancel (by omega)]; exact h
        have := S'.min'_le _ hmem
        omega
    -- find? succeeds
    have hC : ∃ i ∈ List.range s, (decide ((a : ZMod n) ^ (2 ^ i * t) ≠ 1 ∧
        (a : ZMod n) ^ (2 ^ i * t) ≠ -1 ∧ (a : ZMod n) ^ (2 ^ (i + 1) * t) = 1)) = true :=
      ⟨i0, List.mem_range.mpr hi0s, by simp only [decide_eq_true_eq]; exact ⟨hne_1, hne_m1, hx1⟩⟩
    unfold millerSplit
    simp only [← hs, ← ht]
    split
    · next i hf =>
      have hCi := List.find?_some hf
      simp only [decide_eq_true_eq] at hCi
      obtain ⟨c1, c2, c3⟩ := hCi
      apply split_of_sqrt hp hq hpq hp2 hq2 _ _ c1 c2
      rw [← pow_mul]
      have : 2 ^ i * t * 2 = 2 ^ (i + 1) * t := by ring
      rw [this]; exact c3
    · next hf =>
      exfalso
      rw [List.find?_eq_none] at hf
      obtain ⟨i, hi, hci⟩ := hC
      exact hf i hi hci
  -- H is proper
  have hHtop : H ≠ ⊤ := by
    intro htop
    set C := ZMod.chineseRemainder (coprime_pq hp hq hpq)
    let cv : ZMod n := C.symm ((C b).1, 1)
    let cv' : ZMod n := C.symm ((C ((b⁻¹ : (ZMod n)ˣ) : ZMod n)).1, 1)
    have hcc : cv * cv' = 1 := by
      apply C.injective
      simp only [cv, cv', map_mul, RingEquiv.apply_symm_apply, map_one]
      ext
      · show (C b).1 * (C ((b⁻¹ : (ZMod n)ˣ) : ZMod n)).1 = (1 : ZMod p × ZMod q).1
        rw [← Prod.fst_mul, ← map_mul, Units.mul_inv, map_one]
      · simp
    let c : (ZMod n)ˣ := Units.mkOfMulEqOne cv cv' hcc
    have hcH : c ∈ H := htop ▸ Subgroup.mem_top c
    have hcm : C ((c : ZMod n) ^ (2 ^ j * t)) = (-1, 1) := by
      show C (cv ^ (2 ^ j * t)) = _
      rw [map_pow]
      simp only [cv, RingEquiv.apply_symm_apply]
      ext
      · rw [Prod.pow_fst]
        show ((C b).1) ^ (2 ^ j * t) = -1
        have : (b : ZMod n) ^ (2 ^ j * t) = -1 := hb
        rw [← Prod.pow_fst, ← map_pow, this, map_neg, map_one]; rfl
      · simp
    rcases hcH with h | h
    · rw [h, map_one] at hcm
      exact neg_one_ne_one_of_odd hp hp2 (congrArg Prod.fst hcm).symm
    · rw [h, map_neg, map_one] at hcm
      have := congrArg Prod.snd hcm
      exact neg_one_ne_one_of_odd hq hq2 this
  -- counting
  have hcard := card_le_half_of_ne_top H hHtop
  have hG : (0 : ℝ) < (Nat.card (ZMod n)ˣ : ℝ) := by exact_mod_cast Nat.card_pos
  calc (1 : ℝ) / 2 ≤ 1 - (Nat.card H : ℝ) / (Nat.card (ZMod n)ˣ : ℝ) := by
        rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hG]
        have : (2 : ℝ) * Nat.card H ≤ Nat.card (ZMod n)ˣ := by exact_mod_cast hcard
        linarith
    _ = prob (fun a : (ZMod n)ˣ => a ∉ H) := by
        rw [prob_compl, prob_mem_subgroup]
    _ ≤ _ := prob_mono hsucc

end CityRSA

-- ===== FDH1 =====
namespace CityRSA

variable (k : Key) {M : Type} [Fintype M] [DecidableEq M]

lemma fdh_state_mono (qS : ℕ) (H : M → (ZMod k.n)ˣ) {α : Type}
    (comp : OComp (M ⊕ M) (ZMod k.n) α) (L : List M) :
    ∀ m ∈ L, m ∈ (comp.run (fdhO k qS H) L).2 := by
  induction comp generalizing L with
  | ret a => intro m hm; exact hm
  | query qr cont ih =>
    intro m hm
    cases qr with
    | inl x => exact ih _ _ m hm
    | inr x =>
      by_cases h : L.length < qS
      · have : fdhO k qS H L (.inr x) = ((H x : ZMod k.n) ^ k.d, L ++ [x]) := by
          simp [fdhO, h]
        show m ∈ (OComp.run _ (cont (fdhO k qS H L (.inr x)).1) (fdhO k qS H L (.inr x)).2).2
        rw [this]; exact ih _ _ m (List.mem_append_left _ hm)
      · have : fdhO k qS H L (.inr x) = (0, L) := by simp [fdhO, h]
        show m ∈ (OComp.run _ (cont (fdhO k qS H L (.inr x)).1) (fdhO k qS H L (.inr x)).2).2
        rw [this]; exact ih _ _ m hm

lemma fdh_state_len (qS : ℕ) (H : M → (ZMod k.n)ˣ) {α : Type}
    (comp : OComp (M ⊕ M) (ZMod k.n) α) (L : List M) (hL : L.length ≤ qS) :
    (comp.run (fdhO k qS H) L).2.length ≤ qS := by
  induction comp generalizing L with
  | ret a => exact hL
  | query qr cont ih =>
    cases qr with
    | inl x => exact ih _ _ hL
    | inr x =>
      by_cases h : L.length < qS
      · have : fdhO k qS H L (.inr x) = ((H x : ZMod k.n) ^ k.d, L ++ [x]) := by
          simp [fdhO, h]
        show (OComp.run _ (cont (fdhO k qS H L (.inr x)).1) (fdhO k qS H L (.inr x)).2).2.length ≤ qS
        rw [this]; exact ih _ _ (by simp; omega)
      · have : fdhO k qS H L (.inr x) = (0, L) := by simp [fdhO, h]
        show (OComp.run _ (cont (fdhO k qS H L (.inr x)).1) (fdhO k qS H L (.inr x)).2).2.length ≤ qS
        rw [this]; exact ih _ _ hL

/-- The random oracle programmed by Coron's reduction. -/
def Hs {N : ℕ} (y : (ZMod k.n)ˣ) (c : M → Fin N) (r : M → (ZMod k.n)ˣ) : M → (ZMod k.n)ˣ :=
  fun m => if (c m).val = 0 then y * r m ^ k.e else r m ^ k.e

/-- Its inverse in `r`. -/
def Hinv {N : ℕ} (y : (ZMod k.n)ˣ) (c : M → Fin N) (H : M → (ZMod k.n)ˣ) : M → (ZMod k.n)ˣ :=
  fun m => if (c m).val = 0 then (y⁻¹ * H m) ^ k.d else (H m) ^ k.d

lemma Hs_Hinv {N : ℕ} (y : (ZMod k.n)ˣ) (c : M → Fin N) (H : M → (ZMod k.n)ˣ) :
    Hs k y c (Hinv k y c H) = H := by
  funext m; unfold Hs Hinv
  by_cases h : (c m).val = 0
  · simp only [h, if_true, k.upow_de, mul_inv_cancel_left]
  · simp only [h, if_false, k.upow_de]

lemma Hinv_Hs {N : ℕ} (y : (ZMod k.n)ˣ) (c : M → Fin N) (r : M → (ZMod k.n)ˣ) :
    Hinv k y c (Hs k y c r) = r := by
  funext m; unfold Hs Hinv
  by_cases h : (c m).val = 0
  · simp only [h, if_true, inv_mul_cancel_left, k.upow_ed]
  · simp only [h, if_false, k.upow_ed]

lemma coron_agree {N : ℕ} (qS : ℕ) (y : (ZMod k.n)ˣ) (c : M → Fin N) (r : M → (ZMod k.n)ˣ)
    {α : Type} (comp : OComp (M ⊕ M) (ZMod k.n) α) (L : List M)
    (hgood : ∀ m ∈ (comp.run (fdhO k qS (Hs k y c r)) L).2, (c m).val ≠ 0) :
    comp.run (coronO qS k.e (y : ZMod k.n) c r) L = comp.run (fdhO k qS (Hs k y c r)) L := by
  induction comp generalizing L with
  | ret a => rfl
  | query qr cont ih =>
    have hO : coronO qS k.e (y : ZMod k.n) c r L qr = fdhO k qS (Hs k y c r) L qr := by
      cases qr with
      | inl x =>
        simp only [coronO, fdhO, Hs]
        by_cases h : (c x).val = 0 <;> simp [h]
      | inr x =>
        by_cases h : L.length < qS
        · have hx : (c x).val ≠ 0 := by
            apply hgood
            have : fdhO k qS (Hs k y c r) L (.inr x) =
                ((Hs k y c r x : ZMod k.n) ^ k.d, L ++ [x]) := by simp [fdhO, h]
            show x ∈ (OComp.run _ (cont (fdhO k qS (Hs k y c r) L (.inr x)).1)
              (fdhO k qS (Hs k y c r) L (.inr x)).2).2
            rw [this]
            exact fdh_state_mono k qS _ _ _ x (by simp)
          simp only [coronO, fdhO, Hs, h, if_true, hx, if_false]
          congr 1
          have := k.pow_ed (r x : ZMod k.n)
          push_cast
          exact this.symm
        · simp [coronO, fdhO, h]
    show OComp.run _ (cont (coronO qS k.e (y : ZMod k.n) c r L qr).1)
        (coronO qS k.e (y : ZMod k.n) c r L qr).2 =
      OComp.run _ (cont (fdhO k qS (Hs k y c r) L qr).1) (fdhO k qS (Hs k y c r) L qr).2
    rw [hO]
    exact ih _ _ hgood

end CityRSA

-- ===== FDH2 =====
namespace CityRSA

open Finset

/-- Probability that a coordinate of a uniform `c : M → Fin N` pattern holds. -/
lemma coin_pattern_prob {M : Type} [Fintype M] [DecidableEq M] (N : ℕ) [NeZero N]
    (T : Finset M) (m0 : M) (hm0 : m0 ∉ T) :
    prob (fun c : M → Fin N => (∀ m ∈ T, (c m).val ≠ 0) ∧ (c m0).val = 0) =
      (1 / N) * (1 - 1 / N) ^ T.card := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h0 : prob (fun v : Fin N => v.val = 0) = 1 / N := by
    unfold prob
    rw [Fintype.card_fin]
    congr 1
    norm_cast
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have h1 : prob (fun v : Fin N => v.val ≠ 0) = 1 - 1 / N := by
    rw [prob_compl, h0]
  have htrue : prob (fun _ : Fin N => True) = 1 := by
    unfold prob; simp
  rw [prob_congr (F := fun c : M → Fin N => ∀ m, (fun m (v : Fin N) =>
      (m ∈ T → v.val ≠ 0) ∧ (m = m0 → v.val = 0)) m (c m))]
  · rw [prob_pi_forall (fun m (v : Fin N) => (m ∈ T → v.val ≠ 0) ∧ (m = m0 → v.val = 0))]
    have hf : ∀ m, prob (fun v : Fin N => (m ∈ T → v.val ≠ 0) ∧ (m = m0 → v.val = 0)) =
        (if m = m0 then (1 / (N : ℝ)) else if m ∈ T then 1 - 1 / (N : ℝ) else (1 : ℝ)) := by
      intro m
      by_cases hm : m = m0
      · subst hm; simp only [hm0, false_imp_iff, true_and, if_true]; rw [← h0]
        exact prob_congr (fun v => by simp)
      · by_cases hT : m ∈ T
        · simp only [hm, hT, if_false, if_true]; rw [← h1]
          exact prob_congr (fun v => by simp [hm])
        · simp only [hm, hT, if_false]; rw [← htrue]
          exact prob_congr (fun v => by simp [hm, hT])
    simp only [hf]
    rw [Finset.prod_ite, Finset.prod_ite_mem]
    have hs : (Finset.univ.filter (fun m => m = m0)) = {m0} := by ext; simp
    rw [hs, Finset.prod_singleton]
    congr 1
    have : (Finset.univ.filter (fun m => ¬ m = m0)) ∩ T = T := by
      ext m; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun h' => hm0 (h' ▸ h), h⟩
    rw [this, Finset.prod_const]
  · intro c
    constructor
    · rintro ⟨hT, h0⟩ m
      exact ⟨hT m, fun h => h ▸ h0⟩
    · intro h
      exact ⟨fun m hm => (h m).1 hm, (h m0).2 rfl⟩

lemma exp_neg_one_le (q : ℕ) : Real.exp (-1) ≤ (1 - 1 / ((q : ℝ) + 1)) ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : 1 - 1 / ((q : ℝ) + 1) = (1 / (q : ℝ) + 1)⁻¹ := by field_simp; ring
    have h4 : Real.exp (-(1 / (q : ℝ))) ≤ 1 - 1 / ((q : ℝ) + 1) := by
      rw [Real.exp_neg, h1]
      exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
    calc Real.exp (-1) = Real.exp (-(1 / (q : ℝ))) ^ q := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h4 q

end CityRSA

-- ===== FDH3 =====
namespace CityRSA

theorem fdh' (k : Key) {M : Type} [Fintype M] [DecidableEq M] (qS : ℕ) (F : Forger k.n M) :
    advFDH k qS F ≤ Real.exp 1 * (qS + 1) * advRSA k (coronRed (qS + 1) qS F) := by
  classical
  set N := qS + 1
  set U := (ZMod k.n)ˣ
  set R := coronRed (M := M) N qS F
  let out : F.Ω → (M → U) → (M × ZMod k.n) × List M := fun ω H =>
    (F.comp ω k.e).run (fdhO k qS H) []
  let win : F.Ω × (M → U) → Prop := fun w =>
    (out w.1 w.2).1.2 ^ k.e = (w.2 (out w.1 w.2).1.1 : ZMod k.n) ∧
      (out w.1 w.2).1.1 ∉ (out w.1 w.2).2
  let Ev : (F.Ω × (M → U)) × (M → Fin N) → Prop := fun w =>
    win w.1 ∧ (∀ m ∈ (out w.1.1 w.1.2).2, (w.2 m).val ≠ 0) ∧ (w.2 (out w.1.1 w.1.2).1.1).val = 0
  -- Step A: Ev implies reduction success
  have hA : ∀ w : R.Ω × U, Ev ((w.1.1, Hs k (w.2 ^ k.e) w.1.2.1 w.1.2.2), w.1.2.1) →
      (R.run w.1 k.e ((w.2 : ZMod k.n) ^ k.e)) ^ k.e = (w.2 : ZMod k.n) ^ k.e := by
    rintro ⟨⟨ω, c, r⟩, x⟩ ⟨⟨hwin1, hwin2⟩, hgood, hc0⟩
    show (((F.comp ω k.e).run (coronO qS k.e ((x : ZMod k.n) ^ k.e) c r) []).1.2 *
        (((r ((F.comp ω k.e).run (coronO qS k.e ((x : ZMod k.n) ^ k.e) c r) []).1.1)⁻¹ : U) :
          ZMod k.n)) ^ k.e = (x : ZMod k.n) ^ k.e
    rw [show ((x : ZMod k.n) ^ k.e) = ((x ^ k.e : U) : ZMod k.n) by push_cast; rfl]
    rw [coron_agree k qS (x ^ k.e) c r _ [] hgood]
    rw [rsr_event]
    simp only [out] at hwin1 hc0
    rw [hwin1]
    simp only [Hs, hc0, if_true]
  -- Step B: change of variables r ↦ H
  let Φ : ((F.Ω × (M → U)) × (M → Fin N)) × U ≃ R.Ω × U :=
    { toFun := fun w => ((w.1.1.1, w.1.2, Hinv k (w.2 ^ k.e) w.1.2 w.1.1.2), w.2)
      invFun := fun w => (((w.1.1, Hs k (w.2 ^ k.e) w.1.2.1 w.1.2.2), w.1.2.1), w.2)
      left_inv := fun w => by simp [Hs_Hinv]
      right_inv := fun w => by obtain ⟨⟨ω, c, r⟩, x⟩ := w; simp [Hinv_Hs] }
  have hB : prob (fun w : R.Ω × U => Ev ((w.1.1, Hs k (w.2 ^ k.e) w.1.2.1 w.1.2.2), w.1.2.1))
      = prob Ev := by
    rw [← prob_equiv Φ]
    have := prob_fst (β := U) Ev
    rw [← this]
    apply prob_congr
    intro w
    simp [Φ, Hs_Hinv]
  -- Step C: averaging over the coins c
  set β : ℝ := (1 / (N : ℝ)) * (1 - 1 / (N : ℝ)) ^ qS
  have hβ0 : 0 ≤ β := by
    have : (1 : ℝ) / N ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos qS |> Nat.one_le_iff_ne_zero.mpr ∘ Nat.pos_iff_ne_zero.mp
    have : 0 ≤ 1 - (1 : ℝ) / N := by linarith
    positivity
  have hC : β * advFDH k qS F ≤ prob Ev := by
    apply prob_prod_ge Ev win β hβ0
    intro w hw
    have hpat := coin_pattern_prob (M := M) N (out w.1 w.2).2.toFinset (out w.1 w.2).1.1
      (by rw [List.mem_toFinset]; exact hw.2)
    have hcard : (out w.1 w.2).2.toFinset.card ≤ qS :=
      (List.toFinset_card_le _).trans (fdh_state_len k qS w.2 _ [] (by simp))
    calc β ≤ (1 / N) * (1 - 1 / N) ^ (out w.1 w.2).2.toFinset.card := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply pow_le_pow_of_le_one
          · have : (1 : ℝ) / N ≤ 1 := by
              rw [div_le_one (by positivity)]; simp [N]
            linarith
          · have : (0 : ℝ) < 1 / N := by positivity
            linarith
          · exact hcard
      _ = _ := hpat.symm
      _ = _ := prob_congr (fun c => by simp [Ev, hw, List.mem_toFinset])
  -- combine
  have hRSA : β * advFDH k qS F ≤ advRSA k R := by
    calc β * advFDH k qS F ≤ prob Ev := hC
      _ = _ := hB.symm
      _ ≤ advRSA k R := prob_mono hA
  have he := exp_neg_one_le qS
  have hadv0 : 0 ≤ advFDH k qS F := prob_nonneg _
  set a := advFDH k qS F
  set b := advRSA k R
  set z := (1 - 1 / ((qS : ℝ) + 1)) ^ qS
  have hβ : β = (1 / ((qS : ℝ) + 1)) * z := by simp [β, N, z]
  rw [hβ] at hRSA
  have hz : Real.exp (-1) ≤ z := he
  have hq1 : (0 : ℝ) < qS + 1 := by positivity
  have h1 : a * z ≤ (qS + 1) * b := by
    have := mul_le_mul_of_nonneg_left hRSA hq1.le
    calc a * z = (qS + 1) * ((1 / ((qS : ℝ) + 1)) * z * a) := by field_simp
      _ ≤ _ := this
  have h2 : a * Real.exp (-1) ≤ (qS + 1) * b :=
    (mul_le_mul_of_nonneg_left hz hadv0).trans h1
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
  have h4 : Real.exp 1 * (a * Real.exp (-1)) = a := by
    rw [mul_comm a, ← mul_assoc, ← Real.exp_add]; simp
  rw [h4] at h3
  linarith

end CityRSA

open CityRSA in
/-- Solution for `CityRSA.miller`. -/
theorem solution (p q : ℕ) [NeZero (p * q)] (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (k : ℕ) (hk : 0 < k) (hdvd : carmichael p q ∣ k) :
    (1 : ℝ) / 2 ≤
      prob (fun a : (ZMod (p * q))ˣ => IsNontrivialFactor (p * q) (millerSplit (p * q) k a)) := by
  apply CityRSA.miller' <;> assumption
