-- Prove2me | solution 1 for WalledBrauer.SuperSchurWeyl.lemma_7_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:17:48.389054+00:00
-- url     : https://prove2.me/submissions/a2836d4e-08f6-4a18-995d-b806f2e8a1f0

import Mathlib
import Definitions.hex_7f.hex_95.Def_WalledBrauer_SuperSchurWeyl_Weights

open WalledBrauer.SuperSchurWeyl

namespace P2M_8f95f6c8

variable {m n N : ℕ}

lemma sgn_add (a b : ℕ) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn; rw [pow_add]

lemma sgn_eq_of_cast (a b : ℕ) (h : (a : ZMod 2) = (b : ZMod 2)) : sgn a = sgn b := by
  unfold sgn
  rw [neg_one_pow_eq_pow_mod_two (R := ℂ), neg_one_pow_eq_pow_mod_two (R := ℂ) (n := b)]
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [h]

lemma sgn_mul_self (a : ℕ) : sgn a * sgn a = 1 := by
  rw [← sgn_add]; unfold sgn; rw [← two_mul, pow_mul]; norm_num

/-- prefix parity sum -/
def A (m : ℕ) {n N : ℕ} (c : Fin N) (i : Fin N → Fin (m + n)) : ℕ :=
  ∑ d : Fin N, if d < c then par m (i d) else 0

/-- left parity sum -/
def L (m : ℕ) {n N : ℕ} (r : ℕ) (i : Fin N → Fin (m + n)) : ℕ :=
  ∑ d : Fin N, if d.val < r then par m (i d) else 0

/-- right parity sum excluding e -/
def Qe (m : ℕ) {n N : ℕ} (r : ℕ) (e : Fin N) (i : Fin N → Fin (m + n)) : ℕ :=
  ∑ x : Fin N, if r ≤ x.val ∧ x ≠ e then par m (i x) else 0

/-- right pair sum excluding e -/
def Pe (m : ℕ) {n N : ℕ} (r : ℕ) (e : Fin N) (i : Fin N → Fin (m + n)) : ℕ :=
  ∑ x : Fin N, ∑ y : Fin N,
    if r ≤ x.val ∧ x < y ∧ x ≠ e ∧ y ≠ e then par m (i x) * par m (i y) else 0

lemma A_eq (c : Fin N) (i : Fin N → Fin (m + n)) :
    ∑ d ∈ Finset.univ.filter (fun d : Fin N => d < c), par m (i d) = A m c i := by
  rw [Finset.sum_filter]; rfl

lemma rpar_eq (r : ℕ) (i : Fin N → Fin (m + n)) :
    rpar m r i = ∑ x : Fin N, if r ≤ x.val then par m (i x) else 0 := by
  unfold rpar; rw [Finset.sum_filter]

lemma rpp_eq (r : ℕ) (i : Fin N → Fin (m + n)) :
    rpp m r i = ∑ x : Fin N, ∑ y : Fin N,
      if r ≤ x.val ∧ x < y then par m (i x) * par m (i y) else 0 := by
  unfold rpp; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_filter]
  split_ifs with h
  · apply Finset.sum_congr rfl; intro y _; simp [h]
  · symm; apply Finset.sum_eq_zero; intro y _; simp [h]

lemma tpar_eq (r : ℕ) (i : Fin N → Fin (m + n)) : tpar m i = L m r i + rpar m r i := by
  unfold tpar L; rw [rpar_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  split_ifs <;> first | omega | simp

lemma splice_lt {α : Type*} (r : ℕ) (u v : Fin N → α) (x : Fin N) (hx : x.val < r) :
    splice r u v x = u x := by
  unfold splice; rw [if_pos hx]

lemma splice_ge {α : Type*} (r : ℕ) (u v : Fin N → α) (x : Fin N) (hx : ¬ x.val < r) :
    splice r u v x = v x := by
  unfold splice; rw [if_neg hx]

lemma splice_splice_left {α : Type*} (r : ℕ) (u v : Fin N → α) :
    splice r (splice r u v) (splice r v u) = u := by
  funext x; unfold splice; split_ifs <;> rfl

lemma rpar_splice (r : ℕ) (a c : Fin N → Fin (m + n)) : rpar m r (splice r a c) = rpar m r c := by
  rw [rpar_eq, rpar_eq]
  apply Finset.sum_congr rfl; intro x _
  split_ifs with h
  · rw [splice_ge r a c x (by omega)]
  · rfl

lemma rpp_splice (r : ℕ) (a c : Fin N → Fin (m + n)) : rpp m r (splice r a c) = rpp m r c := by
  rw [rpp_eq, rpp_eq]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  split_ifs with h
  · have hy : r ≤ y.val := by have := h.2; rw [Fin.lt_def] at this; omega
    rw [splice_ge r a c x (by omega), splice_ge r a c y (by omega)]
  · rfl

lemma rpar_update_lt (r : ℕ) (i : Fin N → Fin (m + n)) (e : Fin N) (he : e.val < r)
    (v : Fin (m + n)) : rpar m r (Function.update i e v) = rpar m r i := by
  rw [rpar_eq, rpar_eq]
  apply Finset.sum_congr rfl; intro x _
  split_ifs with h
  · have : x ≠ e := fun hx => by subst hx; omega
    rw [Function.update_of_ne this]
  · rfl

lemma rpp_update_lt (r : ℕ) (i : Fin N → Fin (m + n)) (e : Fin N) (he : e.val < r)
    (v : Fin (m + n)) : rpp m r (Function.update i e v) = rpp m r i := by
  rw [rpp_eq, rpp_eq]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  split_ifs with h
  · have hy : r ≤ y.val := by have := h.2; rw [Fin.lt_def] at this; omega
    have h1 : x ≠ e := fun hx => by subst hx; omega
    have h2 : y ≠ e := fun hx => by subst hx; omega
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  · rfl

lemma Qe_update (r : ℕ) (e : Fin N) (i : Fin N → Fin (m + n)) (v : Fin (m + n)) :
    Qe m r e (Function.update i e v) = Qe m r e i := by
  unfold Qe
  apply Finset.sum_congr rfl; intro x _
  split_ifs with h
  · rw [Function.update_of_ne h.2]
  · rfl

lemma Pe_update (r : ℕ) (e : Fin N) (i : Fin N → Fin (m + n)) (v : Fin (m + n)) :
    Pe m r e (Function.update i e v) = Pe m r e i := by
  unfold Pe
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  split_ifs with h
  · rw [Function.update_of_ne h.2.2.1, Function.update_of_ne h.2.2.2]
  · rfl

lemma rpar_decomp (r : ℕ) (e : Fin N) (he : r ≤ e.val) (i : Fin N → Fin (m + n)) :
    rpar m r i = Qe m r e i + par m (i e) := by
  rw [rpar_eq]; unfold Qe
  have hp : par m (i e) = ∑ x : Fin N, if x = e then par m (i x) else 0 := by simp
  rw [hp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : x = e
  · subst hx; simp [he]
  · simp [hx]

lemma dsum_eq (r : ℕ) (e : Fin N) (he : r ≤ e.val) (f : Fin N → ℕ) :
    ∑ x : Fin N, ∑ y : Fin N, (if r ≤ x.val ∧ x < y then
      ((if x = e then f e * f y else 0) + (if y = e then f x * f e else 0)) else 0) =
    f e * ∑ x : Fin N, if r ≤ x.val ∧ x ≠ e then f x else 0 := by
  have h1 : ∀ x y : Fin N, (if r ≤ x.val ∧ x < y then
      ((if x = e then f e * f y else 0) + (if y = e then f x * f e else 0)) else 0) =
      (if x = e then (if e < y then f e * f y else 0) else 0) +
      (if y = e then (if r ≤ x.val ∧ x < e then f x * f e else 0) else 0) := by
    intro x y
    by_cases hx : x = e
    · subst hx
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy, he]
    · by_cases hy : y = e
      · subst hy; simp [hx]
      · simp [hx, hy]
  simp_rw [h1, Finset.sum_add_distrib]
  have h2 : (∑ x : Fin N, ∑ y : Fin N, (if x = e then (if e < y then f e * f y else 0) else 0)) =
      ∑ y : Fin N, (if e < y then f e * f y else 0) := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  have h3 : (∑ x : Fin N, ∑ y : Fin N,
      (if y = e then (if r ≤ x.val ∧ x < e then f x * f e else 0) else 0)) =
      ∑ x : Fin N, (if r ≤ x.val ∧ x < e then f x * f e else 0) := by
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_ite_eq']; simp
  rw [h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : x = e
  · subst hx; simp
  · rcases lt_or_gt_of_ne hx with h | h
    · have : ¬ e < x := not_lt.mpr h.le
      simp [hx, h, this]
      split_ifs <;> simp [mul_comm]
    · have : ¬ x < e := not_lt.mpr h.le
      have hr : r ≤ x.val := by rw [Fin.lt_def] at h; omega
      simp [hx, h, this, hr]

lemma rpp_decomp (r : ℕ) (e : Fin N) (he : r ≤ e.val) (i : Fin N → Fin (m + n)) :
    rpp m r i = Pe m r e i + par m (i e) * Qe m r e i := by
  rw [rpp_eq]; unfold Pe Qe
  rw [← dsum_eq r e he (fun x => par m (i x))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  by_cases hx : x = e
  · subst hx
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  · by_cases hy : y = e
    · subst hy; simp [hx]
    · simp [hx, hy]

lemma L_update_ge (r : ℕ) (i : Fin N → Fin (m + n)) (e : Fin N) (he : r ≤ e.val)
    (v : Fin (m + n)) : L m r (Function.update i e v) = L m r i := by
  unfold L
  apply Finset.sum_congr rfl; intro x _
  split_ifs with h
  · have : x ≠ e := fun hx => by subst hx; omega
    rw [Function.update_of_ne this]
  · rfl

lemma A_update_self (e : Fin N) (i : Fin N → Fin (m + n)) (v : Fin (m + n)) :
    A m e (Function.update i e v) = A m e i := by
  unfold A
  apply Finset.sum_congr rfl; intro d _
  split_ifs with h
  · rw [Function.update_of_ne (ne_of_lt h)]
  · rfl

lemma A_splice_lt (r : ℕ) (e : Fin N) (he : e.val < r) (a c : Fin N → Fin (m + n)) :
    A m e (splice r a c) = A m e a := by
  unfold A
  apply Finset.sum_congr rfl; intro d _
  split_ifs with h
  · rw [splice_lt r a c d (by rw [Fin.lt_def] at h; omega)]
  · rfl

lemma A_splice_ge (r : ℕ) (e : Fin N) (he : r ≤ e.val) (a c : Fin N → Fin (m + n)) :
    A m e (splice r a c) + L m r c = A m e c + L m r a := by
  unfold A L
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d _
  by_cases hd : d.val < r
  · have : d < e := by rw [Fin.lt_def]; omega
    rw [splice_lt r a c d hd]
    simp [this, hd, add_comm]
  · rw [splice_ge r a c d hd]
    simp [hd]

lemma tpar_splice (r : ℕ) (a c : Fin N → Fin (m + n)) :
    tpar m (splice r a c) + tpar m (splice r c a) = tpar m a + tpar m c := by
  unfold tpar
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  unfold splice
  split_ifs
  · rfl
  · rw [add_comm]

lemma slotOp_apply (κ : Fin N → Bool) (e : Fin N) (α β : Fin (m + n))
    (j i : Fin N → Fin (m + n)) :
    slotOp m n κ e α β j i =
      if κ e = true then
        (if i e = β ∧ j = Function.update i e α then
          sgn ((par m α + par m β) * A m e i) else 0)
      else
        (if i e = α ∧ j = Function.update i e β then
          -(sgn ((par m α + par m β) * A m e i) * sgn ((par m α + par m β) * par m α))
          else 0) := by
  unfold slotOp unitOn
  rw [A_eq]
  cases hκ : κ e
  · simp only [Bool.false_eq_true, if_false]
    by_cases h1 : i e = α ∧ j = Function.update i e β
    · obtain ⟨h1, h2⟩ := h1
      have e1 : ∀ d, d ≠ e → j d = i d := by intro d hd; rw [h2]; simp [hd]
      have e2 : i e = α ∧ j e = β := ⟨h1, by rw [h2]; simp⟩
      rw [if_pos e1, if_pos e2, if_pos ⟨h1, h2⟩]; ring
    · rw [if_neg h1]
      split_ifs with h3 h4
      · exfalso; apply h1; refine ⟨h4.1, ?_⟩
        funext d
        by_cases hd : d = e
        · subst hd; simp [h4.2]
        · simp [hd, h3 d hd]
      · simp
      · rfl
  · simp only [if_true]
    by_cases h1 : i e = β ∧ j = Function.update i e α
    · obtain ⟨h1, h2⟩ := h1
      have e1 : ∀ d, d ≠ e → j d = i d := by intro d hd; rw [h2]; simp [hd]
      have e2 : i e = β ∧ j e = α := ⟨h1, by rw [h2]; simp⟩
      rw [if_pos e1, if_pos e2, if_pos ⟨h1, h2⟩, mul_one]
    · rw [if_neg h1]
      split_ifs with h3 h4
      · exfalso; apply h1; refine ⟨h4.1, ?_⟩
        funext d
        by_cases hd : d = e
        · subst hd; simp [h4.2]
        · simp [hd, h3 d hd]
      · simp
      · rfl

lemma actE_mul_apply (κ : Fin N → Bool) (α β : Fin (m + n)) (Y : Op m n N)
    (j i : Fin N → Fin (m + n)) :
    (actE m n κ α β * Y) j i = ∑ e : Fin N,
      if κ e = true then
        (if j e = α then sgn ((par m α + par m β) * A m e j) * Y (Function.update j e β) i
          else 0)
      else
        (if j e = β then
          -(sgn ((par m α + par m β) * A m e j) * sgn ((par m α + par m β) * par m α)) *
            Y (Function.update j e α) i else 0) := by
  rw [Matrix.mul_apply]
  unfold actE
  simp only [Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  simp only [slotOp_apply]
  cases hκ : κ e
  · simp only [Bool.false_eq_true, if_false]
    by_cases hj : j e = β
    · rw [if_pos hj, Finset.sum_eq_single (Function.update j e α)]
      · have h1 : Function.update j e α e = α := by simp
        have h2 : j = Function.update (Function.update j e α) e β := by
          rw [Function.update_idem, Function.update_eq_self_iff.mpr hj.symm]
        rw [if_pos ⟨h1, h2⟩, A_update_self]
      · intro k _ hk
        rw [if_neg]; · simp
        rintro ⟨h1, h2⟩
        apply hk
        rw [h2, Function.update_idem, Function.update_eq_self_iff.mpr h1.symm]
      · simp
    · rw [if_neg hj]
      apply Finset.sum_eq_zero; intro k _
      rw [if_neg]; · simp
      rintro ⟨-, h2⟩; apply hj; rw [h2]; simp
  · simp only [if_true]
    by_cases hj : j e = α
    · rw [if_pos hj, Finset.sum_eq_single (Function.update j e β)]
      · have h1 : Function.update j e β e = β := by simp
        have h2 : j = Function.update (Function.update j e β) e α := by
          rw [Function.update_idem, Function.update_eq_self_iff.mpr hj.symm]
        rw [if_pos ⟨h1, h2⟩, A_update_self]
      · intro k _ hk
        rw [if_neg]; · simp
        rintro ⟨h1, h2⟩
        apply hk
        rw [h2, Function.update_idem, Function.update_eq_self_iff.mpr h1.symm]
      · simp
    · rw [if_neg hj]
      apply Finset.sum_eq_zero; intro k _
      rw [if_neg]; · simp
      rintro ⟨-, h2⟩; apply hj; rw [h2]; simp

lemma mul_actE_apply (κ : Fin N → Bool) (α β : Fin (m + n)) (Z : Op m n N)
    (j i : Fin N → Fin (m + n)) :
    (Z * actE m n κ α β) j i = ∑ e : Fin N,
      if κ e = true then
        (if i e = β then Z j (Function.update i e α) * sgn ((par m α + par m β) * A m e i)
          else 0)
      else
        (if i e = α then Z j (Function.update i e β) *
          -(sgn ((par m α + par m β) * A m e i) * sgn ((par m α + par m β) * par m α))
          else 0) := by
  rw [Matrix.mul_apply]
  unfold actE
  simp only [Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  simp only [slotOp_apply]
  cases hκ : κ e
  · simp only [Bool.false_eq_true, if_false]
    by_cases hi : i e = α
    · rw [if_pos hi, Finset.sum_eq_single (Function.update i e β)]
      · rw [if_pos ⟨hi, rfl⟩]
      · intro k _ hk
        rw [if_neg]; · simp
        rintro ⟨-, h2⟩; exact hk h2
      · simp
    · rw [if_neg hi]
      apply Finset.sum_eq_zero; intro k _
      rw [if_neg]; · simp
      rintro ⟨h1, -⟩; exact hi h1
  · simp only [if_true]
    by_cases hi : i e = β
    · rw [if_pos hi, Finset.sum_eq_single (Function.update i e α)]
      · rw [if_pos ⟨hi, rfl⟩]
      · intro k _ hk
        rw [if_neg]; · simp
        rintro ⟨-, h2⟩; exact hk h2
      · simp
    · rw [if_neg hi]
      apply Finset.sum_eq_zero; intro k _
      rw [if_neg]; · simp
      rintro ⟨h1, -⟩; exact hi h1

def twist (ε : ℕ) (X : Op m n N) : Op m n N :=
  Matrix.of fun j i => sgn (ε * (tpar m j + tpar m i)) * X j i

lemma z2_add_self : ∀ x : ZMod 2, x + x = 0 := by decide
lemma z2_ne : ∀ x y : ZMod 2, x ≠ y → x + y = 1 := by decide

lemma adE_eq (κ : Fin N → Bool) (α β : Fin (m + n)) (X : Op m n N) :
    adE m n κ α β X = actE m n κ α β * X - twist (par m α + par m β) X * actE m n κ α β := by
  simp only [adE, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [← Matrix.smul_mul, ← Matrix.add_mul]
  congr 1
  ext j i
  simp only [evenPart, oddPart, twist, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  split_ifs with h
  · have h' : ((tpar m j : ℕ) : ZMod 2) = (tpar m i : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr h
    have : sgn ((par m α + par m β) * (tpar m j + tpar m i)) = sgn 0 := by
      apply sgn_eq_of_cast
      push_cast
      rw [h', z2_add_self, mul_zero]
    rw [this]; simp [sgn]
  · have h' : ((tpar m j : ℕ) : ZMod 2) ≠ (tpar m i : ZMod 2) := by
      intro h''; exact h ((ZMod.natCast_eq_natCast_iff' _ _ 2).mp h'')
    have : sgn ((par m α + par m β) * (tpar m j + tpar m i)) = sgn (par m α + par m β) := by
      apply sgn_eq_of_cast
      push_cast
      rw [z2_ne _ _ h', mul_one]
    rw [this]; simp


lemma z2_shift : ∀ a b c d : ZMod 2, a + b = c + d → a = c + d + b := by decide

lemma splice_update_left_lt {α : Type*} [DecidableEq α] (r : ℕ) (a c : Fin N → α) (e : Fin N)
    (he : e.val < r) (v : α) :
    splice r (Function.update a e v) c = Function.update (splice r a c) e v := by
  funext x; unfold splice
  by_cases hx : x = e
  · subst hx; simp [he]
  · simp [Function.update_of_ne hx]

lemma splice_update_right_lt {α : Type*} [DecidableEq α] (r : ℕ) (a c : Fin N → α) (e : Fin N)
    (he : e.val < r) (v : α) :
    splice r a (Function.update c e v) = splice r a c := by
  funext x; unfold splice
  split_ifs with hx
  · rfl
  · have : x ≠ e := fun h => by subst h; exact hx he
    rw [Function.update_of_ne this]

lemma splice_update_right_ge {α : Type*} [DecidableEq α] (r : ℕ) (a c : Fin N → α) (e : Fin N)
    (he : ¬ e.val < r) (v : α) :
    splice r a (Function.update c e v) = Function.update (splice r a c) e v := by
  funext x; unfold splice
  by_cases hx : x = e
  · subst hx; simp [he]
  · simp [Function.update_of_ne hx]

lemma splice_update_left_ge {α : Type*} [DecidableEq α] (r : ℕ) (a c : Fin N → α) (e : Fin N)
    (he : ¬ e.val < r) (v : α) :
    splice r (Function.update a e v) c = splice r a c := by
  funext x; unfold splice
  split_ifs with hx
  · have : x ≠ e := fun h => by subst h; exact he hx
    rw [Function.update_of_ne this]
  · rfl

/-- the flip sign exponent -/
def Fx (m : ℕ) {n N : ℕ} (r : ℕ) (a c : Fin N → Fin (m + n)) : ℕ :=
  (rpar m r a + rpar m r c) * rpar m r c + rpp m r a + rpp m r c

lemma Fx_update_left_lt (r : ℕ) (a c : Fin N → Fin (m + n)) (e : Fin N) (he : e.val < r)
    (v : Fin (m + n)) : Fx m r (Function.update a e v) c = Fx m r a c := by
  unfold Fx; rw [rpar_update_lt r a e he, rpp_update_lt r a e he]

lemma Fx_update_right_lt (r : ℕ) (a c : Fin N → Fin (m + n)) (e : Fin N) (he : e.val < r)
    (v : Fin (m + n)) : Fx m r a (Function.update c e v) = Fx m r a c := by
  unfold Fx; rw [rpar_update_lt r c e he, rpp_update_lt r c e he]

lemma W1 (r : ℕ) (e : Fin N) (he : r ≤ e.val) (a c : Fin N → Fin (m + n)) (α β : Fin (m + n))
    (hc : c e = α) :
    sgn (Fx m r a c) * sgn ((par m α + par m β) * A m e (splice r a c)) =
      sgn ((par m α + par m β) * (tpar m a + tpar m (Function.update c e β))) *
        sgn (Fx m r a (Function.update c e β)) * sgn ((par m α + par m β) * A m e c) *
        sgn ((par m α + par m β) * par m α) := by
  rw [← sgn_add, ← sgn_add, ← sgn_add, ← sgn_add]
  apply sgn_eq_of_cast
  have hA := A_splice_ge r e he a c
  have hA' : ((A m e (splice r a c) : ℕ) : ZMod 2) = A m e c + L m r a + L m r c :=
    z2_shift _ _ _ _ (by have := congrArg (Nat.cast : ℕ → ZMod 2) hA; push_cast at this; exact this)
  unfold Fx
  rw [tpar_eq r a, tpar_eq r (Function.update c e β), L_update_ge r c e he,
    rpar_decomp r e he (Function.update c e β), rpp_decomp r e he (Function.update c e β),
    Qe_update, Pe_update, Function.update_self, rpar_decomp r e he c, rpp_decomp r e he c, hc]
  push_cast
  rw [hA']
  generalize ((rpar m r a : ℕ) : ZMod 2) = x1
  generalize ((rpp m r a : ℕ) : ZMod 2) = x2
  generalize ((L m r a : ℕ) : ZMod 2) = x3
  generalize ((L m r c : ℕ) : ZMod 2) = x4
  generalize ((Qe m r e c : ℕ) : ZMod 2) = x5
  generalize ((Pe m r e c : ℕ) : ZMod 2) = x6
  generalize ((A m e c : ℕ) : ZMod 2) = x7
  generalize ((par m α : ℕ) : ZMod 2) = x8
  generalize ((par m β : ℕ) : ZMod 2) = x9
  revert x1 x2 x3 x4 x5 x6 x7 x8 x9
  decide

lemma W2 (r : ℕ) (e : Fin N) (he : r ≤ e.val) (a c : Fin N → Fin (m + n)) (α β : Fin (m + n))
    (ha : a e = β) :
    sgn (Fx m r a c) * sgn ((par m α + par m β) * (tpar m (Function.update a e α) + tpar m c)) *
      sgn ((par m α + par m β) * A m e (splice r c a)) =
      sgn ((par m α + par m β) * A m e a) * sgn ((par m α + par m β) * par m α) *
        sgn (Fx m r (Function.update a e α) c) := by
  rw [← sgn_add, ← sgn_add, ← sgn_add, ← sgn_add]
  apply sgn_eq_of_cast
  have hA := A_splice_ge r e he c a
  have hA' : ((A m e (splice r c a) : ℕ) : ZMod 2) = A m e a + L m r c + L m r a :=
    z2_shift _ _ _ _ (by have := congrArg (Nat.cast : ℕ → ZMod 2) hA; push_cast at this; exact this)
  unfold Fx
  rw [tpar_eq r (Function.update a e α), tpar_eq r c, L_update_ge r a e he,
    rpar_decomp r e he (Function.update a e α), rpp_decomp r e he (Function.update a e α),
    Qe_update, Pe_update, Function.update_self, rpar_decomp r e he a, rpp_decomp r e he a, ha]
  push_cast
  rw [hA']
  generalize ((rpar m r c : ℕ) : ZMod 2) = x1
  generalize ((rpp m r c : ℕ) : ZMod 2) = x2
  generalize ((L m r a : ℕ) : ZMod 2) = x3
  generalize ((L m r c : ℕ) : ZMod 2) = x4
  generalize ((Qe m r e a : ℕ) : ZMod 2) = x5
  generalize ((Pe m r e a : ℕ) : ZMod 2) = x6
  generalize ((A m e a : ℕ) : ZMod 2) = x7
  generalize ((par m α : ℕ) : ZMod 2) = x8
  generalize ((par m β : ℕ) : ZMod 2) = x9
  revert x1 x2 x3 x4 x5 x6 x7 x8 x9
  decide


lemma flipEnd_apply (r s : ℕ) (X : Op m n (r + s)) (a c : Fin (r + s) → Fin (m + n)) :
    flipEnd m n r s X a c = sgn (Fx m r a c) * X (splice r a c) (splice r c a) := rfl

theorem equivariance (r s : ℕ) (α β : Fin (m + n)) (X : Op m n (r + s)) :
    flipEnd m n r s (adE m n (allV (r + s)) α β X) =
      adE m n (mixed r s) α β (flipEnd m n r s X) := by
  rw [adE_eq, adE_eq]
  ext a c
  simp only [Matrix.sub_apply, flipEnd_apply, actE_mul_apply, mul_actE_apply]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro e _
  have hV : allV (r + s) e = true := rfl
  simp only [hV, if_true]
  by_cases he : e.val < r
  · have hM : mixed r s e = true := by simp [mixed, he]
    simp only [hM, if_true, splice_lt r a c e he, splice_lt r c a e he, A_splice_lt r e he,
      twist, Matrix.of_apply, flipEnd_apply]
    rw [splice_update_left_lt r a c e he, splice_update_right_lt r c a e he,
      Fx_update_left_lt r a c e he, splice_update_right_lt r a c e he,
      splice_update_left_lt r c a e he, Fx_update_right_lt r a c e he]
    have ht : tpar m (splice r a c) + tpar m (Function.update (splice r c a) e α) =
        tpar m a + tpar m (Function.update c e α) := by
      rw [← splice_update_left_lt r c a e he α, ← splice_update_right_lt r a c e he α]
      exact tpar_splice r a (Function.update c e α)
    rw [ht]
    split_ifs <;> ring
  · have hM : mixed r s e = false := by simp [mixed, he]
    have he' : r ≤ e.val := not_lt.mp he
    simp only [hM, Bool.false_eq_true, if_false, splice_ge r a c e he, splice_ge r c a e he,
      twist, Matrix.of_apply, flipEnd_apply]
    rw [splice_update_left_ge r a c e he, splice_update_right_ge r c a e he,
      splice_update_right_ge r a c e he, splice_update_left_ge r c a e he]
    have ht2 : tpar m (splice r a c) + tpar m (Function.update (splice r c a) e α) =
        tpar m (Function.update a e α) + tpar m c := by
      rw [← splice_update_right_ge r c a e he α, ← splice_update_left_ge r a c e he α]
      exact tpar_splice r (Function.update a e α) c
    rw [ht2]
    by_cases hce : c e = α <;> by_cases hae : a e = β
    · have h1 := W1 r e he' a c α β hce
      have h2 := W2 r e he' a c α β hae
      simp only [hce, hae, if_true]
      linear_combination (X (Function.update (splice r a c) e β) (splice r c a)) * h1 -
        (X (splice r a c) (Function.update (splice r c a) e α)) * h2
    · have h1 := W1 r e he' a c α β hce
      simp only [hce, hae, if_true, if_false]
      linear_combination (X (Function.update (splice r a c) e β) (splice r c a)) * h1
    · have h2 := W2 r e he' a c α β hae
      simp only [hce, hae, if_true, if_false]
      linear_combination -(X (splice r a c) (Function.update (splice r c a) e α)) * h2
    · simp only [hce, hae, if_false]
      ring

lemma flipEnd_flipEnd (r s : ℕ) (X : Op m n (r + s)) (a c : Fin (r + s) → Fin (m + n)) :
    flipEnd m n r s (flipEnd m n r s X) a c = sgn (rpar m r a + rpar m r c) * X a c := by
  rw [flipEnd_apply, flipEnd_apply, splice_splice_left, splice_splice_left]
  rw [← mul_assoc, ← sgn_add]
  congr 1
  apply sgn_eq_of_cast
  unfold Fx
  rw [rpar_splice, rpar_splice, rpp_splice, rpp_splice]
  push_cast
  generalize ((rpar m r a : ℕ) : ZMod 2) = x1
  generalize ((rpar m r c : ℕ) : ZMod 2) = x2
  generalize ((rpp m r a : ℕ) : ZMod 2) = x3
  generalize ((rpp m r c : ℕ) : ZMod 2) = x4
  revert x1 x2 x3 x4
  decide

lemma flipEnd_injective (r s : ℕ) : Function.Injective (flipEnd m n r s) := by
  intro X Y h
  ext a c
  have := congrArg (fun Z => flipEnd m n r s Z a c) h
  simp only [flipEnd_flipEnd] at this
  have hs : sgn (rpar m r a + rpar m r c) ≠ 0 := by
    unfold sgn; exact pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hs this

lemma flipEnd_bijective (r s : ℕ) : Function.Bijective (flipEnd m n r s) :=
  ⟨flipEnd_injective r s, LinearMap.injective_iff_surjective.mp (flipEnd_injective r s)⟩

lemma endG_map (r s : ℕ) :
    (EndG m n (allV (r + s))).map (flipEnd m n r s) = EndG m n (mixed r s) := by
  have hbij := flipEnd_bijective (m := m) (n := n) r s
  ext Y
  simp only [Submodule.mem_map, EndG, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · rintro ⟨X, hX, rfl⟩ a b
    rw [← equivariance, hX a b, map_zero]
  · intro hY
    obtain ⟨X, rfl⟩ := hbij.2 Y
    refine ⟨X, ?_, rfl⟩
    intro a b
    apply hbij.1
    rw [equivariance, hY a b, map_zero]

end P2M_8f95f6c8

theorem solution (m n r s : ℕ) :
    Function.Bijective (flipEnd m n r s) ∧
    (∀ (a b : Fin (m + n)) (X : Op m n (r + s)),
        flipEnd m n r s (adE m n (allV (r + s)) a b X) =
          adE m n (mixed r s) a b (flipEnd m n r s X)) ∧
    (EndG m n (allV (r + s))).map (flipEnd m n r s) = EndG m n (mixed r s) :=
  ⟨P2M_8f95f6c8.flipEnd_bijective r s, P2M_8f95f6c8.equivariance r s, P2M_8f95f6c8.endG_map r s⟩
