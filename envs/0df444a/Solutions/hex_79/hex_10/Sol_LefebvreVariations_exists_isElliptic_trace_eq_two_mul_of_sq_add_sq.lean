-- Prove2me | solution 1 for LefebvreVariations.exists_isElliptic_trace_eq_two_mul_of_sq_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T09:06:56.42241+00:00
-- url     : https://prove2.me/submissions/df98a3d1-00ef-4920-855d-390dd150bc5f

import Mathlib

set_option autoImplicit false

open Finset

namespace TraceAux

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The character sum of `y² = x³ − kx`. -/
noncomputable def S (k : F) : ℤ := ∑ x : F, quadraticChar F (x ^ 3 - k * x)

theorem S_scale (k : F) {t : F} (ht : t ≠ 0) :
    S (k * t ^ 2) = quadraticChar F t * S k := by
  unfold S
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ t ht)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (Equiv.mulLeft₀ t ht x) ^ 3 - k * t ^ 2 * (Equiv.mulLeft₀ t ht x) =
      t ^ 2 * t * (x ^ 3 - k * x) := by
    show (t * x) ^ 3 - k * t ^ 2 * (t * x) = t ^ 2 * t * (x ^ 3 - k * x)
    ring
  rw [h, map_mul, map_mul, map_pow, quadraticChar_sq_one ht, one_mul]

theorem sum_char_mul_sub (hF : ringChar F ≠ 2) {w : F} (hw : w ≠ 0) :
    ∑ k : F, quadraticChar F (k * (k - w)) = -1 := by
  have h1 : ∑ k : F, quadraticChar F (k * (k - w)) =
      ∑ k ∈ univ.filter (fun k : F => k ≠ 0), quadraticChar F (1 - w * k⁻¹) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_pos hk]
      have h : k * (k - w) = k ^ 2 * (1 - w * k⁻¹) := by
        field_simp
      rw [h, map_mul, map_pow, quadraticChar_sq_one hk, one_mul]
  have h2 : ∑ k ∈ univ.filter (fun k : F => k ≠ 0), quadraticChar F (1 - w * k⁻¹) =
      ∑ z ∈ univ.filter (fun z : F => z ≠ 1), quadraticChar F z := by
    refine Finset.sum_nbij' (fun k => 1 - w * k⁻¹) (fun z => w * (1 - z)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_filter.1 hk).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => mul_ne_zero hw (inv_ne_zero hk0) (by linear_combination -h)⟩
    · intro z hz
      have hz1 : z ≠ 1 := (Finset.mem_filter.1 hz).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        mul_ne_zero hw (inv_ne_zero (sub_ne_zero.2 (Ne.symm hz1)))⟩
    · intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_filter.1 hk).2
      show w * (1 - (1 - w * k⁻¹))⁻¹ = k
      have h : 1 - (1 - w * k⁻¹) = w * k⁻¹ := by ring
      rw [h, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
    · intro z hz
      have hz1 : z ≠ 1 := (Finset.mem_filter.1 hz).2
      have hz' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
      show 1 - w * (w * (1 - z)⁻¹)⁻¹ = z
      rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
      ring
    · intro k _
      rfl
  have h3 : ∑ z ∈ univ.filter (fun z : F => z ≠ 1), quadraticChar F z = -1 := by
    rw [Finset.filter_ne' univ (1 : F), Finset.sum_erase_eq_sub (Finset.mem_univ _),
      quadraticChar_sum_zero hF, map_one]
    norm_num
  rw [h1, h2, h3]

theorem sum_char_sub_mul_sub (hF : ringChar F ≠ 2) {u v : F} (huv : u ≠ v) :
    ∑ k : F, quadraticChar F ((k - u) * (k - v)) = -1 := by
  rw [← sum_char_mul_sub hF (sub_ne_zero.2 huv.symm), ← Equiv.sum_comp (Equiv.addRight u)]
  refine Finset.sum_congr rfl fun k _ => ?_
  show quadraticChar F ((k + u - u) * (k + u - v)) = quadraticChar F (k * (k - (v - u)))
  congr 1
  ring

theorem sum_char_sub_sq (u : F) :
    ∑ k : F, quadraticChar F ((k - u) * (k - u)) = (Fintype.card F : ℤ) - 1 := by
  have h : ∀ k : F, quadraticChar F ((k - u) * (k - u)) = if k = u then 0 else 1 := by
    intro k
    by_cases hk : k = u
    · simp [hk]
    · rw [if_neg hk, ← pow_two, quadraticChar_sq_one' (sub_ne_zero.2 hk)]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, Finset.filter_ne' univ u, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]
  have hc : 1 ≤ Fintype.card F := Fintype.card_pos
  simp only [nsmul_eq_mul, mul_one]
  omega

theorem sum_filter_sq_eq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) (x : F) :
    ∑ y : F, (if x ^ 2 = y ^ 2 then quadraticChar F (x * y) else 0) = if x = 0 then 0 else 2 := by
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl]
    exact Finset.sum_eq_zero fun y _ => by simp
  · rw [if_neg hx, ← Finset.sum_filter]
    have hne : x ≠ -x := by
      intro h
      have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
      have h3 : (2 : F) * x = 0 := by linear_combination h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h2 h4
      · exact hx h4
    have hset : univ.filter (fun y : F => x ^ 2 = y ^ 2) = {x, -x} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro h
        have h5 : (y - x) * (y + x) = 0 := by linear_combination -h
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact Or.inl (by linear_combination h6)
        · exact Or.inr (by linear_combination h6)
      · rintro (rfl | rfl) <;> ring
    have e1 : quadraticChar F (x * x) = 1 := by
      rw [← pow_two]
      exact quadraticChar_sq_one' hx
    have e2 : quadraticChar F (x * -x) = 1 := by
      rw [show x * -x = -1 * (x * x) by ring, map_mul, hneg, e1, one_mul]
    rw [hset, Finset.sum_pair hne, e1, e2]
    norm_num

theorem sum_ne_zero_const (c : ℤ) :
    ∑ x : F, (if x = 0 then (0 : ℤ) else c) = ((Fintype.card F : ℤ) - 1) * c := by
  have hc : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.filter_ne' univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub hc]
  norm_num

/-- `∑ₖ S(k)² = 2q(q − 1)` when `−1` is a square. -/
theorem sum_S_sq (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) :
    ∑ k : F, S k ^ 2 = 2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have hterm : ∀ k : F, S k ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F (x * y) * quadraticChar F ((k - x ^ 2) * (k - y ^ 2)) := by
    intro k
    unfold S
    rw [pow_two, Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← map_mul, ← map_mul]
    congr 1
    ring
  have hy : ∀ x y : F, ∑ k : F,
      quadraticChar F (x * y) * quadraticChar F ((k - x ^ 2) * (k - y ^ 2)) =
      quadraticChar F (x * y) * ((if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) else 0) - 1) := by
    intro x y
    rw [← Finset.mul_sum]
    congr 1
    by_cases h : x ^ 2 = y ^ 2
    · rw [if_pos h, ← h, sum_char_sub_sq]
    · rw [if_neg h, sum_char_sub_mul_sub hF h]
      ring
  have hx : ∀ x : F, ∑ y : F,
      quadraticChar F (x * y) * ((if x ^ 2 = y ^ 2 then (Fintype.card F : ℤ) else 0) - 1) =
      (Fintype.card F : ℤ) * (if x = 0 then 0 else 2) -
        quadraticChar F x * ∑ y : F, quadraticChar F y := by
    intro x
    rw [← sum_filter_sq_eq hF hneg x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul]
    split_ifs <;> ring
  calc ∑ k : F, S k ^ 2
      = ∑ k : F, ∑ x : F, ∑ y : F,
          quadraticChar F (x * y) * quadraticChar F ((k - x ^ 2) * (k - y ^ 2)) :=
        sum_congr rfl fun k _ => hterm k
    _ = ∑ x : F, ∑ y : F, ∑ k : F,
          quadraticChar F (x * y) * quadraticChar F ((k - x ^ 2) * (k - y ^ 2)) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : F, ((Fintype.card F : ℤ) * (if x = 0 then 0 else 2) -
          quadraticChar F x * ∑ y : F, quadraticChar F y) :=
        sum_congr rfl fun x _ => by rw [sum_congr rfl fun y _ => hy x y, hx x]
    _ = 2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, quadraticChar_sum_zero hF,
          sum_ne_zero_const]
        ring

theorem sum_comp_sq (hF : ringChar F ≠ 2) (f : F → ℤ) {c : F} (hc : c ≠ 0) :
    ∑ t : F, f (c * t ^ 2) = ∑ k : F, (1 + quadraticChar F (k * c⁻¹)) * f k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : F => c * t ^ 2) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun k _ => ?_
  have h1 : ∀ t ∈ univ.filter (fun t : F => c * t ^ 2 = k), f (c * t ^ 2) = f k :=
    fun t ht => by rw [(mem_filter.1 ht).2]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  congr 1
  have h2 := quadraticChar_card_sqrts hF (k * c⁻¹)
  have h3 : univ.filter (fun t : F => c * t ^ 2 = k) = {x : F | x ^ 2 = k * c⁻¹}.toFinset := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [← h, mul_comm c, mul_assoc, mul_inv_cancel₀ hc, mul_one]
    · intro h
      rw [h, mul_comm, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rw [h3, h2]
  ring

theorem S_zero (hF : ringChar F ≠ 2) : S (0 : F) = 0 := by
  unfold S
  rw [← quadraticChar_sum_zero hF]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx]
  · rw [zero_mul, sub_zero, map_pow, pow_succ, quadraticChar_sq_one hx, one_mul]

/-- `S(1)² + S(g)² = 4q` for a non-square `g`, when `−1` is a square. -/
theorem S_one_sq_add (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = 1) {g : F}
    (hg : quadraticChar F g = -1) : S (1 : F) ^ 2 + S g ^ 2 = 4 * (Fintype.card F : ℤ) := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hginv : quadraticChar F g⁻¹ = -1 := by
    have h := map_mul (quadraticChar F) g⁻¹ g
    rw [inv_mul_cancel₀ hg0, map_one, hg] at h
    linarith
  have hq : (1 : ℤ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have l : ∑ t : F, (S (1 * t ^ 2) ^ 2 + S (g * t ^ 2) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * (S (1 : F) ^ 2 + S g ^ 2) := by
    have h : ∀ t : F, S (1 * t ^ 2) ^ 2 + S (g * t ^ 2) ^ 2 =
        if t = 0 then 0 else (S (1 : F) ^ 2 + S g ^ 2) := by
      intro t
      by_cases ht : t = 0
      · subst ht
        simp [S_zero hF]
      · rw [if_neg ht, S_scale _ ht, S_scale _ ht, mul_pow, mul_pow, quadraticChar_sq_one ht,
          one_mul, one_mul]
    rw [sum_congr rfl fun t _ => h t, sum_ne_zero_const]
  have key : ((Fintype.card F : ℤ) - 1) * (S (1 : F) ^ 2 + S g ^ 2) = 2 * ∑ k : F, S k ^ 2 := by
    rw [← l, Finset.sum_add_distrib, sum_comp_sq hF (fun k => S k ^ 2) one_ne_zero,
      sum_comp_sq hF (fun k => S k ^ 2) hg0, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [inv_one, mul_one, map_mul, hginv]
    ring
  have hne : ((Fintype.card F : ℤ) - 1) ≠ 0 := by linarith
  refine mul_left_cancel₀ hne ?_
  rw [key, sum_S_sq hF hneg]
  ring

/-! ### Integers -/

theorem two_dvd_of_sq_add_sq {s r n : ℤ} (h : s ^ 2 + r ^ 2 = 4 * n) : (2 : ℤ) ∣ s ∧ (2 : ℤ) ∣ r := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s = 2 * m ∨ s = 2 * m + 1 := ⟨s / 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, r = 2 * k ∨ r = 2 * k + 1 := ⟨r / 2, by omega⟩
  rcases hm with rfl | rfl <;> rcases hk with rfl | rfl
  · exact ⟨⟨m, rfl⟩, ⟨k, rfl⟩⟩
  · exfalso
    obtain ⟨T, hT⟩ : ∃ T : ℤ, 4 * T + 1 = 4 * n := ⟨m ^ 2 + k ^ 2 + k, by linear_combination h⟩
    omega
  · exfalso
    obtain ⟨T, hT⟩ : ∃ T : ℤ, 4 * T + 1 = 4 * n := ⟨m ^ 2 + m + k ^ 2, by linear_combination h⟩
    omega
  · exfalso
    obtain ⟨T, hT⟩ : ∃ T : ℤ, 4 * T + 2 = 4 * n :=
      ⟨m ^ 2 + m + k ^ 2 + k, by linear_combination h⟩
    omega

theorem eq_of_dvd_of_sq_add_sq {q u v a A B : ℤ} (hq : 0 < q) (huv : u ^ 2 + v ^ 2 = q ^ 2)
    (hdvd : q ∣ u) (ha : a * q = A * u + B * v) : a = A ∨ a = -A ∨ a = B ∨ a = -B := by
  obtain ⟨c, rfl⟩ := hdvd
  have hq0 : q ≠ 0 := hq.ne'
  have hc1 : c ≤ 1 := by
    by_contra hlt
    have h2 : 2 ≤ c := by omega
    nlinarith [sq_nonneg v, mul_pos hq hq, mul_self_nonneg (c - 2)]
  have hc2 : -1 ≤ c := by
    by_contra hlt
    have h2 : c ≤ -2 := by omega
    nlinarith [sq_nonneg v, mul_pos hq hq, mul_self_nonneg (c + 2)]
  interval_cases c
  · -- c = -1
    have hv : v = 0 := by
      have : v ^ 2 = 0 := by linear_combination huv
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    right; left
    refine mul_right_cancel₀ hq0 ?_
    rw [ha, hv]
    ring
  · -- c = 0
    have hv : v ^ 2 = q ^ 2 := by linear_combination huv
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hv with hv | hv
    · right; right; left
      refine mul_right_cancel₀ hq0 ?_
      rw [ha, hv]
      ring
    · right; right; right
      refine mul_right_cancel₀ hq0 ?_
      rw [ha, hv]
      ring
  · -- c = 1
    have hv : v = 0 := by
      have : v ^ 2 = 0 := by linear_combination huv
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    left
    refine mul_right_cancel₀ hq0 ?_
    rw [ha, hv]
    ring

/-- A prime is a sum of two squares in essentially one way. -/
theorem two_squares_unique {p : ℕ} (hp : p.Prime) {a b A B : ℤ} (h1 : a ^ 2 + b ^ 2 = p)
    (h2 : A ^ 2 + B ^ 2 = p) : a = A ∨ a = -A ∨ a = B ∨ a = -B := by
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hprod : (p : ℤ) ∣ (a * A - b * B) * (a * A + b * B) :=
    ⟨a ^ 2 + A ^ 2 - p, by linear_combination (A ^ 2 - (p : ℤ)) * h1 - b ^ 2 * h2⟩
  rcases hprime.dvd_or_dvd hprod with h | h
  · exact eq_of_dvd_of_sq_add_sq hpos (u := a * A - b * B) (v := a * B + b * A)
      (by linear_combination (A ^ 2 + B ^ 2) * h1 + (p : ℤ) * h2) h
      (by linear_combination (-a) * h2)
  · exact eq_of_dvd_of_sq_add_sq hpos (u := a * A + b * B) (v := a * B - b * A)
      (by linear_combination (A ^ 2 + B ^ 2) * h1 + (p : ℤ) * h2) h
      (by linear_combination (-a) * h2)

theorem sq_emod_four (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a = 2 * m ∨ a = 2 * m + 1 := ⟨a / 2, by omega⟩
  rcases hm with rfl | rfl
  · left
    have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
    omega
  · right
    have : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
    omega

/-! ### Counting points -/

open WeierstrassCurve

/-- The points of an elliptic curve over a finite field: the point at infinity and the affine
solutions of the Weierstrass equation. -/
theorem card_point {F : Type} [Field F] [Fintype F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      1 + (Finset.univ.filter (fun q : F × F =>
        q.2 ^ 2 + W.a₁ * q.1 * q.2 + W.a₃ * q.2 =
          q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆)).card := by
  classical
  let S := {q : F × F // q.2 ^ 2 + W.a₁ * q.1 * q.2 + W.a₃ * q.2 =
    q.1 ^ 3 + W.a₂ * q.1 ^ 2 + W.a₄ * q.1 + W.a₆}
  let e : W.toAffine.Point ≃ Option S :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), (Affine.equation_iff x y).1 h.1⟩
      invFun := fun o => match o with
        | none => .zero
        | some q => .some q.1.1 q.1.2
            (Affine.equation_iff_nonsingular.1
              ((Affine.equation_iff q.1.1 q.1.2).2 q.2))
      left_inv := by
        rintro (_ | ⟨x, y, h⟩) <;> rfl
      right_inv := by
        rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype,
    add_comm]


/-- The curve `y² = x³ − kx` has `q + 1 + S(k)` points. -/
theorem exists_curve (hF : ringChar F ≠ 2) {k : F} (hk : k ≠ 0) :
    ∃ E : WeierstrassCurve F, E.IsElliptic ∧
      (Fintype.card F : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = -S k := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hΔ : (⟨0, 0, 0, -k, 0⟩ : WeierstrassCurve F).Δ = 2 ^ 6 * k ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hE : (⟨0, 0, 0, -k, 0⟩ : WeierstrassCurve F).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 (by rw [hΔ]; exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 hk))⟩
  refine ⟨⟨0, 0, 0, -k, 0⟩, hE, ?_⟩
  rw [card_point]
  have hcount : ((Finset.univ.filter (fun q : F × F =>
      q.2 ^ 2 + (0 : F) * q.1 * q.2 + (0 : F) * q.2 =
        q.1 ^ 3 + (0 : F) * q.1 ^ 2 + (-k) * q.1 + 0)).card : ℤ) =
      (Fintype.card F : ℤ) + S k := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    have hx : ∀ x : F, ∑ y : F, (if y ^ 2 + (0 : F) * x * y + (0 : F) * y =
        x ^ 3 + (0 : F) * x ^ 2 + (-k) * x + 0 then (1 : ℤ) else 0) =
        quadraticChar F (x ^ 3 - k * x) + 1 := by
      intro x
      rw [← quadraticChar_card_sqrts hF (x ^ 3 - k * x), Set.toFinset_ofPred, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      simp only [zero_mul, add_zero]
      rw [eq_iff_iff]
      constructor
      · intro h
        rw [h]
        ring
      · intro h
        rw [h]
        ring
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ]
    unfold S
    simp
    ring
  push_cast
  rw [hcount]
  ring

theorem exists_curve_two_one :
    ∃ E : WeierstrassCurve (ZMod 2), E.IsElliptic ∧ Nat.card E.toAffine.Point = 1 := by
  have hE : (⟨0, 0, 1, 1, 1⟩ : WeierstrassCurve (ZMod 2)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 (by decide)⟩
  exact ⟨⟨0, 0, 1, 1, 1⟩, hE, by rw [card_point]; decide⟩

theorem exists_curve_two_five :
    ∃ E : WeierstrassCurve (ZMod 2), E.IsElliptic ∧ Nat.card E.toAffine.Point = 5 := by
  have hE : (⟨0, 0, 1, 1, 0⟩ : WeierstrassCurve (ZMod 2)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 (by decide)⟩
  exact ⟨⟨0, 0, 1, 1, 0⟩, hE, by rw [card_point]; decide⟩

end TraceAux

open TraceAux

theorem solution (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (hab : a ^ 2 + b ^ 2 = p) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
      (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = 2 * a := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    have hab' : a ^ 2 + b ^ 2 = 2 := by exact_mod_cast hab
    have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
    have ha2 : -1 ≤ a := by nlinarith [sq_nonneg b]
    have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a]
    have hb2 : -1 ≤ b := by nlinarith [sq_nonneg a]
    interval_cases a
    · obtain ⟨E, hE, hc⟩ := exists_curve_two_five
      exact ⟨E, hE, by rw [hc]; norm_num⟩
    · exfalso
      interval_cases b <;> norm_num at hab'
    · obtain ⟨E, hE, hc⟩ := exists_curve_two_one
      exact ⟨E, hE, by rw [hc]; norm_num⟩
  · have hF : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    have hcard : (Fintype.card (ZMod p) : ℤ) = p := by rw [ZMod.card]
    have hmod : p % 4 ≠ 3 := by
      have h1 := sq_emod_four a
      have h2 := sq_emod_four b
      have h3 : (p : ℤ) % 4 ≠ 3 := by
        rw [← hab]
        omega
      omega
    have hneg : quadraticChar (ZMod p) (-1) = 1 :=
      (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2
        (ZMod.exists_sq_eq_neg_one_iff.2 hmod)
    obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hF
    have hg0 : g ≠ 0 := by
      rintro rfl
      simp at hg
    have h4 := S_one_sq_add hF hneg hg
    rw [hcard] at h4
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := two_dvd_of_sq_add_sq h4
    have hAB : A ^ 2 + B ^ 2 = p := by
      rw [hA, hB] at h4
      linarith
    have key : ∀ k : ZMod p, k ≠ 0 → -S k = 2 * a →
        ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
          (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = 2 * a := by
      intro k hk hS
      obtain ⟨E, hE, hc⟩ := exists_curve hF hk
      exact ⟨E, hE, by rw [← hcard, hc, hS]⟩
    rcases two_squares_unique hp hab hAB with h | h | h | h
    · -- a = A: k = g²
      refine key (1 * g ^ 2) (mul_ne_zero one_ne_zero (pow_ne_zero 2 hg0)) ?_
      rw [S_scale _ hg0, hg, hA, h]
      ring
    · -- a = -A: k = 1
      refine key 1 one_ne_zero ?_
      rw [hA, h]
      ring
    · -- a = B: k = g³
      refine key (g * g ^ 2) (mul_ne_zero hg0 (pow_ne_zero 2 hg0)) ?_
      rw [S_scale _ hg0, hg, hB, h]
      ring
    · -- a = -B: k = g
      refine key g hg0 ?_
      rw [hB, h]
      ring

