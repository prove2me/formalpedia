-- Prove2me | solution 1 for LefebvreVariations.exists_isElliptic_trace_eq_of_sq_add_three_sq_eq_four_mul
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T09:15:11.11013+00:00
-- url     : https://prove2.me/submissions/3b6a200e-7f97-40fe-935a-05ed7e261285

import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset WeierstrassCurve

namespace CubicAux

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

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

theorem sum_ne_zero_const (c : ℤ) :
    ∑ x : F, (if x = 0 then (0 : ℤ) else c) = ((Fintype.card F : ℤ) - 1) * c := by
  have hc : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.filter_ne' univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub hc]
  norm_num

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

/-! ### The character sum of `y² = x³ + k` -/

noncomputable def T (k : F) : ℤ := ∑ x : F, quadraticChar F (x ^ 3 + k)

theorem T_scale (k : F) {s : F} (hs : s ≠ 0) :
    T (k * s ^ 3) = quadraticChar F s * T k := by
  unfold T
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ s hs)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (Equiv.mulLeft₀ s hs x) ^ 3 + k * s ^ 3 = s ^ 2 * s * (x ^ 3 + k) := by
    show (s * x) ^ 3 + k * s ^ 3 = s ^ 2 * s * (x ^ 3 + k)
    ring
  rw [h, map_mul, map_mul, map_pow, quadraticChar_sq_one hs, one_mul]

theorem T_zero (hF : ringChar F ≠ 2) : T (0 : F) = 0 := by
  unfold T
  rw [← quadraticChar_sum_zero hF]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx]
  · rw [add_zero, map_pow, pow_succ, quadraticChar_sq_one hx, one_mul]

theorem sum_char_add (hF : ringChar F ≠ 2) (d : F) : ∑ k : F, quadraticChar F (k + d) = 0 :=
  (Equiv.sum_comp (Equiv.addRight d) (fun k => (quadraticChar F k : ℤ))).trans
    (quadraticChar_sum_zero hF)

theorem sum_char_sq_add (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ t : F, quadraticChar F (t ^ 2 + d) = -1 := by
  have h := sum_comp_sq hF (fun k => (quadraticChar F (k + d) : ℤ)) (one_ne_zero : (1 : F) ≠ 0)
  simp only [one_mul, inv_one, mul_one] at h
  rw [h]
  have h2 : ∀ k : F, (1 + quadraticChar F k) * quadraticChar F (k + d) =
      quadraticChar F (k + d) + quadraticChar F (k * (k - (-d))) := by
    intro k
    rw [map_mul, sub_neg_eq_add]
    ring
  rw [sum_congr rfl fun k _ => h2 k, sum_add_distrib, sum_char_add hF,
    sum_char_mul_sub hF (neg_ne_zero.2 hd)]
  norm_num

theorem sum_T_sq_arg (hF : ringChar F ≠ 2) : ∑ r : F, T (r ^ 2) = 0 := by
  unfold T
  rw [Finset.sum_comm]
  have h : ∀ x : F, ∑ r : F, quadraticChar F (x ^ 3 + r ^ 2) =
      ((Fintype.card F : ℤ) - 1) + (if x = 0 then 0 else -(Fintype.card F : ℤ)) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [if_pos rfl, add_zero, ← sum_char_sub_sq (0 : F)]
      refine sum_congr rfl fun r _ => ?_
      congr 1
      ring
    · rw [if_neg hx, ← sub_eq_add_neg]
      have h1 := sum_char_sq_add hF (pow_ne_zero 3 hx)
      have h2 : ∑ r : F, quadraticChar F (x ^ 3 + r ^ 2) = -1 := by
        rw [← h1]
        refine sum_congr rfl fun r _ => ?_
        rw [add_comm]
      rw [h2]
      ring
  rw [sum_congr rfl fun x _ => h x, sum_add_distrib, sum_const, card_univ, sum_ne_zero_const]
  simp only [nsmul_eq_mul]
  ring

/-! ### Cubes -/

/-- The number of solutions `s` of `dⁱ s³ = r`. -/
def N (d : F) (i : ℕ) (r : F) : ℕ := (univ.filter (fun s : F => d ^ i * s ^ 3 = r)).card

theorem N_le_three {d : F} (hd0 : d ≠ 0) (i : ℕ) (r : F) : N d i r ≤ 3 := by
  unfold N
  have hsub : univ.filter (fun s : F => d ^ i * s ^ 3 = r) ⊆
      (Polynomial.nthRoots 3 (r / d ^ i)).toFinset := by
    intro s hs
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
    have h := (mem_filter.1 hs).2
    exact eq_div_of_mul_eq (pow_ne_zero i hd0) (by rw [mul_comm]; exact h)
  calc (univ.filter (fun s : F => d ^ i * s ^ 3 = r)).card
      ≤ (Polynomial.nthRoots 3 (r / d ^ i)).toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (Polynomial.nthRoots 3 (r / d ^ i)) := Multiset.toFinset_card_le _
    _ ≤ 3 := Polynomial.card_nthRoots 3 _

theorem sum_N (d : F) (i : ℕ) : ∑ r : F, N d i r = Fintype.card F := by
  unfold N
  rw [← Finset.card_univ (α := F)]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun s : F => d ^ i * s ^ 3) (s := univ)
    (t := univ) (fun _ _ => mem_univ _)).symm

theorem N_zero {d : F} (hd0 : d ≠ 0) (i : ℕ) : N d i 0 = 1 := by
  unfold N
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext s
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (pow_ne_zero i hd0)
    · exact pow_eq_zero_iff (by norm_num) |>.1 h1
  · rintro rfl
    simp

theorem N_eq_zero {d : F} {i : ℕ} {r : F} (h : ∀ s : F, d ^ i * s ^ 3 ≠ r) : N d i r = 0 := by
  unfold N
  exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s _ => h s)

theorem exists_of_N_ne_zero {d : F} {i : ℕ} {r : F} (h : N d i r ≠ 0) :
    ∃ s : F, d ^ i * s ^ 3 = r := by
  unfold N at h
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨s, (mem_filter.1 hs).2⟩

section NotCube

variable {d : F} (hd : ∀ s : F, s ^ 3 ≠ d)

include hd

theorem d_ne_zero : d ≠ 0 := fun h => hd 0 (by rw [h]; ring)

theorem no01 {r s s' : F} (hr : r ≠ 0) (h0 : s ^ 3 = r) (h1 : d * s' ^ 3 = r) : False := by
  have hs' : s' ≠ 0 := by
    rintro rfl
    exact hr (by rw [← h1]; ring)
  refine hd (s / s') ?_
  rw [div_pow, div_eq_iff (pow_ne_zero 3 hs'), h0, h1]

theorem no02 {r s s' : F} (hr : r ≠ 0) (h0 : s ^ 3 = r) (h2 : d ^ 2 * s' ^ 3 = r) : False := by
  have hs : s ≠ 0 := by
    rintro rfl
    exact hr (by rw [← h0]; ring)
  refine hd (d * s' / s) ?_
  rw [div_pow, div_eq_iff (pow_ne_zero 3 hs), h0, ← h2]
  ring

theorem no12 {r s s' : F} (hr : r ≠ 0) (h1 : d * s ^ 3 = r) (h2 : d ^ 2 * s' ^ 3 = r) : False := by
  have hd0 := d_ne_zero hd
  have hs' : s' ≠ 0 := by
    rintro rfl
    exact hr (by rw [← h2]; ring)
  refine hd (s / s') ?_
  rw [div_pow, div_eq_iff (pow_ne_zero 3 hs')]
  have h3 : d * s ^ 3 = d * (d * s' ^ 3) := by rw [h1, ← h2]; ring
  exact mul_left_cancel₀ hd0 h3

/-- Every element is `s³`, `d s³` or `d² s³`, in exactly three ways in all. -/
theorem N_add (r : F) : N d 0 r + N d 1 r + N d 2 r = 3 := by
  have hd0 := d_ne_zero hd
  have hle : ∀ r : F, N d 0 r + N d 1 r + N d 2 r ≤ 3 := by
    intro r
    by_cases hr : r = 0
    · subst hr
      rw [N_zero hd0, N_zero hd0, N_zero hd0]
    · by_cases h0 : N d 0 r = 0
      · by_cases h1 : N d 1 r = 0
        · rw [h0, h1]
          simpa using N_le_three hd0 2 r
        · obtain ⟨s, hs⟩ := exists_of_N_ne_zero h1
          have h2 : N d 2 r = 0 :=
            N_eq_zero fun s' hs' => no12 hd hr (by simpa using hs) hs'
          rw [h0, h2]
          simpa using N_le_three hd0 1 r
      · obtain ⟨s, hs⟩ := exists_of_N_ne_zero h0
        have hs0 : s ^ 3 = r := by simpa using hs
        have h1 : N d 1 r = 0 := N_eq_zero fun s' hs' => no01 hd hr hs0 (by simpa using hs')
        have h2 : N d 2 r = 0 := N_eq_zero fun s' hs' => no02 hd hr hs0 hs'
        rw [h1, h2]
        simpa using N_le_three hd0 0 r
  have htot : ∑ r : F, (N d 0 r + N d 1 r + N d 2 r) = ∑ _r : F, 3 := by
    rw [sum_add_distrib, sum_add_distrib, sum_N, sum_N, sum_N, sum_const, card_univ, smul_eq_mul]
    ring
  exact (Finset.sum_eq_sum_iff_of_le (fun r _ => hle r)).1 htot r (mem_univ r)

theorem N_cube {x : F} (hx : x ≠ 0) : N d 0 (x ^ 3) = 3 := by
  have hr : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have h1 : N d 1 (x ^ 3) = 0 := N_eq_zero fun s' hs' => no01 hd hr rfl (by simpa using hs')
  have h2 : N d 2 (x ^ 3) = 0 := N_eq_zero fun s' hs' => no02 hd hr rfl hs'
  have h := N_add hd (x ^ 3)
  omega

theorem sum_cubic_classes (H : F → ℤ) :
    ∑ s : F, (H (s ^ 3) + H (d * s ^ 3) + H (d ^ 2 * s ^ 3)) = 3 * ∑ r : F, H r := by
  have hfib : ∀ i : ℕ, ∑ s : F, H (d ^ i * s ^ 3) = ∑ r : F, (N d i r : ℤ) * H r := by
    intro i
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : F => d ^ i * s ^ 3) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun r _ => ?_
    have h1 : ∀ s ∈ univ.filter (fun s : F => d ^ i * s ^ 3 = r), H (d ^ i * s ^ 3) = H r :=
      fun s hs => by rw [(mem_filter.1 hs).2]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    rfl
  have e0 := hfib 0
  have e1 := hfib 1
  have e2 := hfib 2
  simp only [pow_zero, one_mul, pow_one] at e0 e1
  rw [sum_add_distrib, sum_add_distrib, e0, e1, e2, ← sum_add_distrib, ← sum_add_distrib,
    Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h3 : ((N d 0 r : ℤ) + N d 1 r + N d 2 r) = 3 := by exact_mod_cast N_add hd r
  linear_combination (H r) * h3

theorem card_cube_eq (x : F) :
    (univ.filter (fun y : F => x ^ 3 = y ^ 3)).card = if x = 0 then 1 else 3 := by
  have hd0 := d_ne_zero hd
  have h : (univ.filter (fun y : F => x ^ 3 = y ^ 3)).card = N d 0 (x ^ 3) := by
    unfold N
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, pow_zero, one_mul]
    exact eq_comm
  rw [h]
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl, show (0 : F) ^ 3 = 0 by ring, N_zero hd0]
  · rw [if_neg hx, N_cube hd hx]

/-- `∑ₖ T(k)² = 2q(q − 1)`. -/
theorem sum_T_sq (hF : ringChar F ≠ 2) :
    ∑ k : F, T k ^ 2 = 2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have hterm : ∀ k : F, T k ^ 2 = ∑ x : F, ∑ y : F,
      quadraticChar F ((k - (-x ^ 3)) * (k - (-y ^ 3))) := by
    intro k
    unfold T
    rw [pow_two, Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← map_mul]
    congr 1
    ring
  have hy : ∀ x y : F, ∑ k : F, quadraticChar F ((k - (-x ^ 3)) * (k - (-y ^ 3))) =
      (if x ^ 3 = y ^ 3 then (Fintype.card F : ℤ) else 0) - 1 := by
    intro x y
    by_cases h : x ^ 3 = y ^ 3
    · rw [if_pos h, ← h, sum_char_sub_sq]
    · rw [if_neg h, sum_char_sub_mul_sub hF (fun h' => h (neg_injective h'))]
      ring
  have hx : ∀ x : F, ∑ y : F, ((if x ^ 3 = y ^ 3 then (Fintype.card F : ℤ) else 0) - 1) =
      2 * (Fintype.card F : ℤ) + (if x = 0 then 0 else 2 * (Fintype.card F : ℤ)) -
        2 * (Fintype.card F : ℤ) := by
    intro x
    rw [sum_sub_distrib, Finset.sum_ite, sum_const_zero, add_zero, sum_const, sum_const,
      card_cube_eq hd x, card_univ]
    by_cases hx0 : x = 0
    · rw [if_pos hx0, if_pos hx0]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · rw [if_neg hx0, if_neg hx0]
      simp only [nsmul_eq_mul]
      push_cast
      ring
  calc ∑ k : F, T k ^ 2
      = ∑ k : F, ∑ x : F, ∑ y : F, quadraticChar F ((k - (-x ^ 3)) * (k - (-y ^ 3))) :=
        sum_congr rfl fun k _ => hterm k
    _ = ∑ x : F, ∑ y : F, ∑ k : F, quadraticChar F ((k - (-x ^ 3)) * (k - (-y ^ 3))) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x : F, (2 * (Fintype.card F : ℤ) + (if x = 0 then 0 else 2 * (Fintype.card F : ℤ)) -
          2 * (Fintype.card F : ℤ)) :=
        sum_congr rfl fun x _ => by rw [sum_congr rfl fun y _ => hy x y, hx x]
    _ = 2 * (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
        rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_ne_zero_const, card_univ]
        simp only [nsmul_eq_mul]
        ring

/-- `T(1)² + T(d)² + T(d²)² = 6q`. -/
theorem T_sq_sum (hF : ringChar F ≠ 2) :
    T (1 : F) ^ 2 + T d ^ 2 + T (d ^ 2) ^ 2 = 6 * (Fintype.card F : ℤ) := by
  have hq : (1 : ℤ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have h := sum_cubic_classes hd (fun k => T k ^ 2)
  have hs : ∀ s : F, T (s ^ 3) ^ 2 + T (d * s ^ 3) ^ 2 + T (d ^ 2 * s ^ 3) ^ 2 =
      if s = 0 then 0 else (T (1 : F) ^ 2 + T d ^ 2 + T (d ^ 2) ^ 2) := by
    intro s
    by_cases hs0 : s = 0
    · subst hs0
      simp [T_zero hF]
    · have e0 : T (s ^ 3) = quadraticChar F s * T (1 : F) := by
        have h0 := T_scale (1 : F) hs0
        rwa [one_mul] at h0
      rw [if_neg hs0, e0, T_scale _ hs0, T_scale _ hs0, mul_pow, mul_pow, mul_pow,
        quadraticChar_sq_one hs0, one_mul, one_mul, one_mul]
  rw [sum_congr rfl fun s _ => hs s, sum_ne_zero_const, sum_T_sq hd hF] at h
  have hne : ((Fintype.card F : ℤ) - 1) ≠ 0 := by linarith
  refine mul_left_cancel₀ hne ?_
  rw [h]
  ring

/-- `T(1) + T(d²) + T(d⁴) = 0`. -/
theorem T_sum (hF : ringChar F ≠ 2) : T (1 : F) + T (d ^ 2) + T (d ^ 4) = 0 := by
  have hq : (1 : ℤ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have h := sum_cubic_classes hd (fun r => T (r ^ 2))
  have hs : ∀ s : F, T ((s ^ 3) ^ 2) + T ((d * s ^ 3) ^ 2) + T ((d ^ 2 * s ^ 3) ^ 2) =
      if s = 0 then 0 else (T (1 : F) + T (d ^ 2) + T (d ^ 4)) := by
    intro s
    by_cases hs0 : s = 0
    · subst hs0
      simp [T_zero hF]
    · have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
      have e0 : (s ^ 3) ^ 2 = 1 * (s ^ 2) ^ 3 := by ring
      have e1 : (d * s ^ 3) ^ 2 = d ^ 2 * (s ^ 2) ^ 3 := by ring
      have e2 : (d ^ 2 * s ^ 3) ^ 2 = d ^ 4 * (s ^ 2) ^ 3 := by ring
      rw [if_neg hs0, e0, e1, e2, T_scale _ hs2, T_scale _ hs2, T_scale _ hs2,
        quadraticChar_sq_one' hs0, one_mul, one_mul, one_mul]
  rw [sum_congr rfl fun s _ => hs s, sum_ne_zero_const, sum_T_sq_arg hF] at h
  have hne : ((Fintype.card F : ℤ) - 1) ≠ 0 := by linarith
  refine mul_left_cancel₀ hne ?_
  rw [h]
  ring

theorem T_pow_four_sq : T (d ^ 4) ^ 2 = T d ^ 2 := by
  have hd0 := d_ne_zero hd
  rw [show d ^ 4 = d * d ^ 3 by ring, T_scale _ hd0, mul_pow, quadraticChar_sq_one hd0, one_mul]

end NotCube

/-- If `q ≡ 1 (mod 3)`, some element of `F` is not a cube. -/
theorem exists_not_cube (hq : Fintype.card F % 3 = 1) : ∃ d : F, ∀ s : F, s ^ 3 ≠ d := by
  have hdvd : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have hw1 : w ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hw
    norm_num at hw
  have hw3 : w ^ 3 = 1 := by
    rw [← hw]
    exact pow_orderOf_eq_one w
  have hninj : ¬ Function.Injective (fun x : F => x ^ 3) := by
    intro hinj
    have h1 : (fun x : F => x ^ 3) (w : F) = (fun x : F => x ^ 3) 1 := by
      show (w : F) ^ 3 = 1 ^ 3
      rw [one_pow, ← Units.val_pow_eq_pow_val, hw3, Units.val_one]
    exact hw1 (Units.ext (hinj h1))
  by_contra hall
  push Not at hall
  exact hninj (Finite.injective_iff_surjective.2 fun d => hall d)

/-! ### Integers -/

theorem param_of_sum_zero {a0 a1 a2 n : ℤ} (h1 : a0 + a1 + a2 = 0)
    (h2 : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 6 * n) :
    ∃ M : ℤ, a0 ^ 2 + 3 * M ^ 2 = 4 * n ∧ 2 * a1 = -a0 + 3 * M ∧ 2 * a2 = -a0 - 3 * M := by
  have h3 : (3 : ℤ) ∣ (a1 - a2) ^ 2 :=
    ⟨4 * n - a0 ^ 2, by linear_combination 2 * h2 + (a0 - a1 - a2) * h1⟩
  obtain ⟨M, hM⟩ := Int.prime_three.dvd_of_dvd_pow h3
  refine ⟨M, ?_, ?_, ?_⟩
  · have h4 : 3 * (a0 ^ 2 + 3 * M ^ 2) = 3 * (4 * n) := by
      linear_combination 2 * h2 + (a0 - a1 - a2) * h1 - (3 * M + a1 - a2) * hM
    linarith
  · linarith
  · linarith

theorem cases_of_dvd {q u v t A M : ℤ} (hq : 0 < q) (hprime : Prime q) (hq3 : ¬ q ∣ 3)
    (huv : u ^ 2 + 3 * v ^ 2 = 16 * q ^ 2) (hdvd : q ∣ u) (ht : 4 * q * t = A * u + 3 * M * v) :
    t = A ∨ t = -A ∨ 2 * t = A + 3 * M ∨ 2 * t = A - 3 * M ∨ 2 * t = -A + 3 * M ∨
      2 * t = -A - 3 * M := by
  obtain ⟨c, rfl⟩ := hdvd
  have hq0 : q ≠ 0 := hq.ne'
  have hv : q ∣ v := by
    have h1 : q ∣ 3 * v ^ 2 := ⟨16 * q - q * c ^ 2, by linear_combination huv⟩
    rcases hprime.dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 hq3
    · exact hprime.dvd_of_dvd_pow h2
  obtain ⟨e, rfl⟩ := hv
  have hce : c ^ 2 + 3 * e ^ 2 = 16 := by
    have h1 : q ^ 2 * (c ^ 2 + 3 * e ^ 2) = q ^ 2 * 16 := by linear_combination huv
    exact mul_left_cancel₀ (pow_ne_zero 2 hq0) h1
  have ht' : 4 * t = A * c + 3 * M * e := by
    have h1 : q * (4 * t) = q * (A * c + 3 * M * e) := by linear_combination ht
    exact mul_left_cancel₀ hq0 h1
  have hc1 : c ≤ 4 := by nlinarith [sq_nonneg e]
  have hc2 : -4 ≤ c := by nlinarith [sq_nonneg e]
  have he1 : e ≤ 2 := by nlinarith [sq_nonneg c]
  have he2 : -2 ≤ e := by nlinarith [sq_nonneg c]
  interval_cases c <;> interval_cases e <;>
    first
    | (exfalso; revert hce; norm_num; done)
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; left; linarith)
    | (right; right; right; left; linarith)
    | (right; right; right; right; left; linarith)
    | (right; right; right; right; right; linarith)

/-- The representations of `4p` by `x² + 3y²`. -/
theorem three_squares_unique {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {t m A M : ℤ}
    (h1 : t ^ 2 + 3 * m ^ 2 = 4 * p) (h2 : A ^ 2 + 3 * M ^ 2 = 4 * p) :
    t = A ∨ t = -A ∨ 2 * t = A + 3 * M ∨ 2 * t = A - 3 * M ∨ 2 * t = -A + 3 * M ∨
      2 * t = -A - 3 * M := by
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hq3 : ¬ (p : ℤ) ∣ 3 := by
    intro h
    have h' : p ∣ 3 := by exact_mod_cast h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h')
  have hprod : (p : ℤ) ∣ (t * A - 3 * m * M) * (t * A + 3 * m * M) :=
    ⟨4 * (t ^ 2 + A ^ 2 - 4 * p), by
      linear_combination (-(3 * M ^ 2)) * h1 + (-(4 * (p : ℤ) - t ^ 2)) * h2⟩
  rcases hprime.dvd_or_dvd hprod with h | h
  · exact cases_of_dvd hpos hprime hq3 (u := t * A - 3 * m * M) (v := t * M + m * A)
      (by linear_combination (A ^ 2 + 3 * M ^ 2) * h1 + 4 * (p : ℤ) * h2) h
      (by linear_combination (-t) * h2)
  · exact cases_of_dvd hpos hprime hq3 (u := t * A + 3 * m * M) (v := t * M - m * A)
      (by linear_combination (A ^ 2 + 3 * M ^ 2) * h1 + 4 * (p : ℤ) * h2) h
      (by linear_combination (-t) * h2)

theorem sq_emod_three (a : ℤ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a = 3 * m ∨ a = 3 * m + 1 ∨ a = 3 * m + 2 := ⟨a / 3, by omega⟩
  rcases hm with rfl | rfl | rfl
  · left
    have : (3 * m) ^ 2 = 3 * (3 * m ^ 2) := by ring
    omega
  · right
    have : (3 * m + 1) ^ 2 = 3 * (3 * m ^ 2 + 2 * m) + 1 := by ring
    omega
  · right
    have : (3 * m + 2) ^ 2 = 3 * (3 * m ^ 2 + 4 * m + 1) + 1 := by ring
    omega

/-! ### Counting points -/

/-- The curve `y² = x³ + k` has `q + 1 + T(k)` points. -/
theorem exists_curve (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) {k : F} (hk : k ≠ 0) :
    ∃ E : WeierstrassCurve F, E.IsElliptic ∧
      (Fintype.card F : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = -T k := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hΔ : (⟨0, 0, 0, 0, k⟩ : WeierstrassCurve F).Δ = -(2 ^ 4 * 3 ^ 3 * k ^ 2) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hE : (⟨0, 0, 0, 0, k⟩ : WeierstrassCurve F).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 (by
      rw [hΔ]
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3))
        (pow_ne_zero 2 hk)))⟩
  refine ⟨⟨0, 0, 0, 0, k⟩, hE, ?_⟩
  rw [card_point]
  have hcount : ((Finset.univ.filter (fun q : F × F =>
      q.2 ^ 2 + (0 : F) * q.1 * q.2 + (0 : F) * q.2 =
        q.1 ^ 3 + (0 : F) * q.1 ^ 2 + (0 : F) * q.1 + k)).card : ℤ) =
      (Fintype.card F : ℤ) + T k := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    have hx : ∀ x : F, ∑ y : F, (if y ^ 2 + (0 : F) * x * y + (0 : F) * y =
        x ^ 3 + (0 : F) * x ^ 2 + (0 : F) * x + k then (1 : ℤ) else 0) =
        quadraticChar F (x ^ 3 + k) + 1 := by
      intro x
      rw [← quadraticChar_card_sqrts hF (x ^ 3 + k), Set.toFinset_ofPred, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      simp only [zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ]
    unfold T
    simp
    ring
  push_cast
  rw [hcount]
  ring

theorem exists_curve_three_one :
    ∃ E : WeierstrassCurve (ZMod 3), E.IsElliptic ∧ Nat.card E.toAffine.Point = 1 := by
  have hE : (⟨0, 0, 0, 2, 2⟩ : WeierstrassCurve (ZMod 3)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 (by decide)⟩
  exact ⟨⟨0, 0, 0, 2, 2⟩, hE, by rw [card_point]; decide⟩

theorem exists_curve_three_four :
    ∃ E : WeierstrassCurve (ZMod 3), E.IsElliptic ∧ Nat.card E.toAffine.Point = 4 := by
  have hE : (⟨0, 0, 0, 1, 0⟩ : WeierstrassCurve (ZMod 3)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 (by decide)⟩
  exact ⟨⟨0, 0, 0, 1, 0⟩, hE, by rw [card_point]; decide⟩

theorem exists_curve_three_seven :
    ∃ E : WeierstrassCurve (ZMod 3), E.IsElliptic ∧ Nat.card E.toAffine.Point = 7 := by
  have hE : (⟨0, 0, 0, 2, 1⟩ : WeierstrassCurve (ZMod 3)).IsElliptic :=
    ⟨isUnit_iff_ne_zero.2 (by decide)⟩
  exact ⟨⟨0, 0, 0, 2, 1⟩, hE, by rw [card_point]; decide⟩

end CubicAux

open CubicAux

theorem solution (p : ℕ) [Fact p.Prime] (t m : ℤ)
    (h : t ^ 2 + 3 * m ^ 2 = 4 * p) :
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
      (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = t := by
  have hp : p.Prime := Fact.out
  have hmod : p = 3 ∨ p % 3 = 1 := by
    have h1 := sq_emod_three t
    have h2 : (p : ℤ) % 3 = t ^ 2 % 3 := by omega
    rcases h1 with h1 | h1
    · left
      have h3 : 3 ∣ p := by omega
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3).symm
    · right
      omega
  rcases hmod with rfl | hmod
  · have h' : t ^ 2 + 3 * m ^ 2 = 12 := by
      have : (4 : ℤ) * ((3 : ℕ) : ℤ) = 12 := by norm_num
      rw [← this]
      exact h
    have ht1 : t ≤ 3 := by nlinarith [sq_nonneg m]
    have ht2 : -3 ≤ t := by nlinarith [sq_nonneg m]
    interval_cases t
    · obtain ⟨E, hE, hc⟩ := exists_curve_three_seven
      exact ⟨E, hE, by rw [hc]; norm_num⟩
    · exfalso; omega
    · exfalso; omega
    · obtain ⟨E, hE, hc⟩ := exists_curve_three_four
      exact ⟨E, hE, by rw [hc]; norm_num⟩
    · exfalso; omega
    · exfalso; omega
    · obtain ⟨E, hE, hc⟩ := exists_curve_three_one
      exact ⟨E, hE, by rw [hc]; norm_num⟩
  · have hp2 : p ≠ 2 := by
      rintro rfl
      norm_num at hmod
    have hp3 : p ≠ 3 := by
      rintro rfl
      norm_num at hmod
    have hF : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    have h3F : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h0)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hd)
    have hcard : (Fintype.card (ZMod p) : ℤ) = p := by rw [ZMod.card]
    obtain ⟨d, hd⟩ := exists_not_cube (F := ZMod p) (by rw [ZMod.card]; exact hmod)
    have hd0 := d_ne_zero hd
    obtain ⟨n, hn⟩ := quadraticChar_exists_neg_one hF
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    have hsum := T_sum hd hF
    have hsq := T_sq_sum hd hF
    rw [hcard, ← T_pow_four_sq hd] at hsq
    obtain ⟨M, hM, h1, h2⟩ := param_of_sum_zero (a0 := T (1 : ZMod p)) (a1 := T (d ^ 2))
      (a2 := T (d ^ 4)) (n := p) hsum (by linarith)
    have key : ∀ k : ZMod p, k ≠ 0 → -T k = t →
        ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧
          (p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ) = t := by
      intro k hk hT
      obtain ⟨E, hE, hc⟩ := exists_curve hF h3F hk
      exact ⟨E, hE, by rw [← hcard, hc, hT]⟩
    have flip : ∀ k : ZMod p, T (k * n ^ 3) = -T k := by
      intro k
      rw [T_scale _ hn0, hn]
      ring
    rcases three_squares_unique hp hp3 h hM with ht | ht | ht | ht | ht | ht
    · -- t = T 1
      exact key (1 * n ^ 3) (mul_ne_zero one_ne_zero (pow_ne_zero 3 hn0)) (by rw [flip, ht]; ring)
    · -- t = -T 1
      exact key 1 one_ne_zero (by rw [ht])
    · -- 2t = T 1 + 3M = -2 T(d⁴)
      exact key (d ^ 4) (pow_ne_zero 4 hd0) (by linarith)
    · -- 2t = T 1 - 3M = -2 T(d²)
      exact key (d ^ 2) (pow_ne_zero 2 hd0) (by linarith)
    · -- 2t = -T 1 + 3M = 2 T(d²)
      exact key (d ^ 2 * n ^ 3) (mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 3 hn0))
        (by rw [flip]; linarith)
    · -- 2t = -T 1 - 3M = 2 T(d⁴)
      exact key (d ^ 4 * n ^ 3) (mul_ne_zero (pow_ne_zero 4 hd0) (pow_ne_zero 3 hn0))
        (by rw [flip]; linarith)

