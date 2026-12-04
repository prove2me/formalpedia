-- Prove2me | solution 1 for LLROPI.Shamir.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:50:42.220905+00:00
-- url     : https://prove2.me/submissions/ca3c0373-0fc3-4c1d-851d-24505d958b6f

import Mathlib
import Definitions.hex_bc.hex_e1.Def_LLROPI_Shamir_Fourier

open Finset Real

namespace LLROPIArc

/-- Elements `≥ c` of `B`, under `g` antitone on `[c, max B]`, sum to at most the block
`g c + ⋯ + g (c + |B| - 1)`. -/
lemma sum_le_right (g : ℤ → ℝ) (c : ℤ) : ∀ (B : Finset ℤ), (∀ b ∈ B, c ≤ b) →
    (∀ a b, c ≤ a → a ≤ b → b ∈ B → g b ≤ g a) →
    ∑ b ∈ B, g b ≤ ∑ j ∈ range B.card, g (c + j) := by
  intro B
  induction B using Finset.induction_on_max with
  | empty => intros; simp
  | insert a s hlt ih =>
    intro hB hg
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert has, card_insert_of_notMem has, sum_range_succ, add_comm]
    have hca : c ≤ a := hB a (mem_insert_self _ _)
    have hsub : s ⊆ Ico c a := fun x hx =>
      mem_Ico.2 ⟨hB x (mem_insert_of_mem hx), hlt x hx⟩
    have hcard : (s.card : ℤ) ≤ a - c := by
      have := card_le_card hsub
      rw [Int.card_Ico] at this
      omega
    apply add_le_add
    · exact ih (fun b hb => hB b (mem_insert_of_mem hb))
        (fun x y hx hxy hy => hg x y hx hxy (mem_insert_of_mem hy))
    · exact hg _ _ (by omega) (by omega) (mem_insert_self _ _)

/-- Mirror image of `sum_le_right`: elements `< c`, block `g (c-1) + ⋯ + g (c - |A|)`. -/
lemma sum_le_left (g : ℤ → ℝ) (c : ℤ) : ∀ (A : Finset ℤ), (∀ a ∈ A, a < c) →
    (∀ a b, b ≤ a → a < c → b ∈ A → g b ≤ g a) →
    ∑ a ∈ A, g a ≤ ∑ j ∈ range A.card, g (c - 1 - j) := by
  intro A
  induction A using Finset.induction_on_min with
  | empty => intros; simp
  | insert a s hlt ih =>
    intro hA hg
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert has, card_insert_of_notMem has, sum_range_succ, add_comm]
    have hac : a < c := hA a (mem_insert_self _ _)
    have hsub : s ⊆ Ioo a c := fun x hx =>
      mem_Ioo.2 ⟨hlt x hx, hA x (mem_insert_of_mem hx)⟩
    have hcard : (s.card : ℤ) ≤ c - a - 1 := by
      have := card_le_card hsub
      rw [Int.card_Ioo] at this
      omega
    apply add_le_add
    · exact ih (fun b hb => hA b (mem_insert_of_mem hb))
        (fun x y hxy hx hy => hg x y hxy hx (mem_insert_of_mem hy))
    · exact hg _ _ (by omega) (by omega) (mem_insert_self _ _)

/-- Points `d n` within angular distance `π` of `θ`: their cosine sum is at most that of a
block of `|N|` consecutive points. -/
lemma arc_sum (d θ : ℝ) (hd : 0 < d) (N : Finset ℤ) (hN : ∀ n ∈ N, |d * n - θ| ≤ π) :
    ∃ m : ℤ, ∑ n ∈ N, cos (d * n - θ) ≤ ∑ j ∈ range N.card, cos (d * (m + j) - θ) := by
  set c : ℤ := ⌈θ / d⌉ with hc
  have hc1 : θ / d ≤ c := Int.le_ceil _
  have hc2 : (c : ℝ) < θ / d + 1 := Int.ceil_lt_add_one _
  set f : ℤ → ℝ := fun n => cos (d * n - θ) with hf
  set A := N.filter (· < c)
  set B := N.filter (fun n => ¬ n < c)
  have hR : ∑ n ∈ B, f n ≤ ∑ j ∈ range B.card, f (c + j) := by
    apply sum_le_right f c B
    · intro b hb; have := (mem_filter.1 hb).2; omega
    · intro a b hca hab hb
      have hbN := (mem_filter.1 hb).1
      have h1 : θ ≤ d * a := by
        have : θ / d ≤ a := le_trans hc1 (by exact_mod_cast hca)
        rwa [div_le_iff₀ hd, mul_comm] at this
      have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
      simp only [hf]
      apply cos_le_cos_of_nonneg_of_le_pi (by linarith) (abs_le.1 (hN b hbN)).2
      nlinarith
  have hL : ∑ n ∈ A, f n ≤ ∑ j ∈ range A.card, f (c - 1 - j) := by
    apply sum_le_left f c A
    · intro a ha; exact (mem_filter.1 ha).2
    · intro a b hba hac hb
      have hbN := (mem_filter.1 hb).1
      have h1 : d * a < θ := by
        have hac' : (a : ℝ) ≤ c - 1 := by
          have : a ≤ c - 1 := by omega
          exact_mod_cast this
        have : (a : ℝ) < θ / d := by linarith
        rwa [lt_div_iff₀ hd, mul_comm] at this
      have h2 : (b : ℝ) ≤ a := by exact_mod_cast hba
      simp only [hf]
      rw [← cos_neg (d * b - θ), ← cos_neg (d * a - θ)]
      apply cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (by have := (abs_le.1 (hN b hbN)).1; linarith)
      nlinarith
  refine ⟨c - A.card, ?_⟩
  have hsplit := sum_filter_add_sum_filter_not N (· < c) f
  have hcard := card_filter_add_card_filter_not (s := N) (· < c)
  rw [← hsplit, ← hcard, sum_range_add]
  have e1 : ∑ j ∈ range A.card, f (c - 1 - j)
      = ∑ j ∈ range A.card, cos (d * ((c - A.card : ℤ) + j) - θ) := by
    rw [← sum_range_reflect (fun j : ℕ => cos (d * ((c - A.card : ℤ) + j) - θ))]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.1 hj
    simp only [hf]
    congr 2
    have : ((A.card - 1 - j : ℕ) : ℤ) = A.card - 1 - j := by omega
    have h' : ((A.card - 1 - j : ℕ) : ℝ) = ((A.card : ℤ) - 1 - j : ℤ) := by exact_mod_cast this
    push_cast
    rw [h']
    push_cast
    ring
  have e2 : ∑ j ∈ range B.card, f (c + j)
      = ∑ j ∈ range B.card, cos (d * ((c - A.card : ℤ) + ((A.card + j : ℕ) : ℤ)) - θ) := by
    apply sum_congr rfl
    intro j _
    simp only [hf]
    push_cast
    ring_nf
  have := add_le_add hL hR
  rw [e1, e2] at this
  push_cast at this ⊢
  exact this

lemma cos_block_le (d θ : ℝ) (m : ℤ) (K : ℕ) :
    ∑ j ∈ range K, cos (d * (m + j) - θ) ≤
      ‖∑ j ∈ range K, (Complex.exp (Complex.I * d)) ^ j‖ := by
  have key : ∑ j ∈ range K, cos (d * (m + j) - θ) =
      (Complex.exp (((d * m - θ : ℝ) : ℂ) * Complex.I) *
        ∑ j ∈ range K, (Complex.exp (Complex.I * d)) ^ j).re := by
    rw [mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show ((d * m - θ : ℝ) : ℂ) * Complex.I + (j : ℂ) * (Complex.I * d) =
        ((d * (m + j) - θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_re]
  rw [key]
  refine le_trans (Complex.re_le_norm _) ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma geom_norm (p : ℕ) (hp : 2 ≤ p) (K : ℕ) (hK : K ≤ p) :
    ‖∑ j ∈ range K, (Complex.exp (Complex.I * (2 * π / p : ℝ))) ^ j‖ =
      sin (π * K / p) / sin (π / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : 0 < sin (π / p) := by
    apply sin_pos_of_pos_of_lt_pi (div_pos pi_pos hp0)
    rw [div_lt_iff₀ hp0]; nlinarith [pi_pos]
  have hsK : 0 ≤ sin (π * K / p) := by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [div_le_iff₀ hp0]
    have : (K : ℝ) ≤ p := by exact_mod_cast hK
    nlinarith [pi_pos]
  set x := Complex.exp (Complex.I * (2 * π / p : ℝ)) with hx
  have hxn : ‖x - 1‖ = 2 * sin (π / p) := by
    rw [hx, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      show 2 * π / p / 2 = π / p by ring, abs_of_pos (by linarith)]
  have hx1 : x ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hxn; linarith
  rw [geom_sum_eq hx1, norm_div, hxn]
  have hxK : x ^ K = Complex.exp (Complex.I * ((2 * π * K / p : ℝ) : ℂ)) := by
    rw [hx, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hxK, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * K / p / 2 = π * K / p by ring, abs_of_nonneg (by linarith)]
  field_simp

end LLROPIArc

open LLROPIArc LLROPI.Shamir in
theorem part1 (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (ξ : ZMod p) (hξ : ξ ≠ 0) :
    ‖LLROPI.Shamir.fourier (indicatorC S) ξ‖ ≤
      Real.sin (Real.pi * density S) / ((p : ℝ) * Real.sin (Real.pi / p)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set d : ℝ := 2 * π / p with hd
  have hdpos : 0 < d := by positivity
  have hdp : d * p = 2 * π := by rw [hd]; field_simp
  set T := S.image (· * ξ) with hT
  have hTcard : T.card = S.card :=
    card_image_of_injective _ (fun a b h => mul_right_cancel₀ hξ h)
  have hfour : LLROPI.Shamir.fourier (indicatorC S) ξ = (∑ t ∈ T, ep t) / (p : ℂ) := by
    unfold LLROPI.Shamir.fourier indicatorC
    rw [hT, sum_image (fun a _ b _ h => mul_right_cancel₀ hξ h)]
    congr 1
    simp [ite_mul, Finset.sum_ite_mem]
  set z := ∑ t ∈ T, ep t with hz
  set θ := Complex.arg z
  have hθ1 : -π < θ := Complex.neg_pi_lt_arg z
  have hθ2 : θ ≤ π := Complex.arg_le_pi z
  -- ‖z‖ as a cosine sum
  have hnorm : ‖z‖ = ∑ t ∈ T, cos (d * (t.val : ℝ) - θ) := by
    have h1 : ‖z‖ = (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * z).re := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [show Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (‖z‖ * Complex.exp (θ * Complex.I))
          = (‖z‖ : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I + θ * Complex.I) by
            rw [Complex.exp_add]; ring]
      push_cast
      simp
    rw [h1, hz, mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro t _
    unfold ep
    rw [← Complex.exp_add]
    rw [show ((-θ : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I * (t.val : ℂ) / (p : ℂ) =
        ((d * (t.val : ℝ) - θ : ℝ) : ℂ) * Complex.I by
          rw [hd]; push_cast; field_simp; ring]
    rw [Complex.exp_ofReal_mul_I_re]
  -- integer representatives within distance π of θ
  let rep : ZMod p → ℤ := fun t =>
    if d * (t.val : ℝ) - θ ≤ π then (t.val : ℤ) else (t.val : ℤ) - p
  have hrep_cos : ∀ t : ZMod p, cos (d * (rep t : ℝ) - θ) = cos (d * (t.val : ℝ) - θ) := by
    intro t
    simp only [rep]
    split_ifs
    · push_cast; rfl
    · push_cast
      rw [show d * ((t.val : ℝ) - p) - θ = (d * t.val - θ) - 2 * π by rw [← hdp]; ring,
        cos_sub_two_pi]
  have hrep_range : ∀ t : ZMod p, |d * (rep t : ℝ) - θ| ≤ π := by
    intro t
    have hv : (t.val : ℝ) < p := by exact_mod_cast ZMod.val_lt t
    have hv0 : (0 : ℝ) ≤ t.val := by positivity
    simp only [rep]
    split_ifs with h
    · push_cast
      rw [abs_le]; constructor <;> nlinarith
    · push_cast
      rw [abs_le]; constructor <;> nlinarith
  have hrep_inj : ∀ t : ZMod p, ((rep t : ℤ) : ZMod p) = t := by
    intro t
    simp only [rep]
    split_ifs <;> simp
  have hinj : Set.InjOn rep T := by
    intro a _ b _ h
    rw [← hrep_inj a, ← hrep_inj b, h]
  set N := T.image rep
  have hNcard : N.card = S.card := by rw [card_image_of_injOn hinj, hTcard]
  have hzN : ‖z‖ = ∑ n ∈ N, cos (d * (n : ℝ) - θ) := by
    rw [hnorm, sum_image hinj]
    exact sum_congr rfl (fun t _ => (hrep_cos t).symm)
  have hNrange : ∀ n ∈ N, |d * (n : ℝ) - θ| ≤ π := by
    intro n hn
    obtain ⟨t, _, rfl⟩ := mem_image.1 hn
    exact hrep_range t
  obtain ⟨m, hm⟩ := arc_sum d θ hdpos N hNrange
  have hK : S.card ≤ p := by
    have := card_le_univ S
    rwa [ZMod.card] at this
  have hz_le : ‖z‖ ≤ sin (π * S.card / p) / sin (π / p) := by
    rw [hzN]
    refine le_trans hm (le_trans (cos_block_le d θ m N.card) ?_)
    rw [hd, geom_norm p hp2 N.card (hNcard ▸ hK), hNcard]
  rw [hfour, norm_div, Complex.norm_natCast]
  unfold density
  rw [show π * ((S.card : ℝ) / p) = π * S.card / p by ring, div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right hz_le hp0.le

theorem part2 (p : ℕ) [Fact p.Prime] (ρ : ℝ) :
    |Real.sin (Real.pi * ρ) / ((p : ℝ) * Real.sin (Real.pi / p))
        - Real.sin (Real.pi * ρ) / Real.pi| ≤ 1 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set x := π / p with hx
  have hx0 : 0 < x := div_pos pi_pos hp0
  have hxle : x ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hp2
  have hpx : (p : ℝ) * x = π := by rw [hx]; field_simp
  have hlow : 2 ≤ (p : ℝ) * sin x := by
    have := mul_le_sin hx0.le hxle
    have h2 : (p : ℝ) * (2 / π * x) = 2 := by
      rw [show (p : ℝ) * (2 / π * x) = 2 / π * (p * x) by ring, hpx]; field_simp
    nlinarith
  have hup : (p : ℝ) * sin x ≤ π := by
    rw [← hpx]; exact mul_le_mul_of_nonneg_left (sin_le hx0.le) hp0.le
  have hcube : π - π ^ 3 / (6 * (p : ℝ) ^ 2) ≤ (p : ℝ) * sin x := by
    have := sin_ge_sub_cube hx0.le
    have e : (p : ℝ) * (x - x ^ 3 / 6) = π - π ^ 3 / (6 * (p : ℝ) ^ 2) := by
      rw [hx]; field_simp
    nlinarith
  set s := sin (π * ρ)
  have hs : |s| ≤ 1 := abs_sin_le_one _
  set q := (p : ℝ) * sin x
  have hq0 : 0 < q := by linarith
  rw [show s / q - s / π = s * ((π - q) / (q * π)) by field_simp, abs_mul]
  have hd0 : 0 ≤ (π - q) / (q * π) := div_nonneg (by linarith) (by positivity)
  rw [abs_of_nonneg hd0]
  have hb : (π - q) / (q * π) ≤ 1 / (p : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : π ^ 2 ≤ 10 := by nlinarith [pi_lt_d2, pi_pos]
    have hpp : 0 < (p : ℝ) ^ 2 := by positivity
    have : (π - q) * (p : ℝ) ^ 2 ≤ π ^ 3 / 6 := by
      have := mul_le_mul_of_nonneg_right (show π - q ≤ π ^ 3 / (6 * (p : ℝ) ^ 2) by linarith)
        hpp.le
      rwa [show π ^ 3 / (6 * (p : ℝ) ^ 2) * (p : ℝ) ^ 2 = π ^ 3 / 6 by field_simp] at this
    nlinarith [pi_pos, pi_gt_three]
  calc |s| * ((π - q) / (q * π)) ≤ 1 * ((π - q) / (q * π)) :=
        mul_le_mul_of_nonneg_right hs hd0
    _ ≤ 1 / (p : ℝ) ^ 2 := by rw [one_mul]; exact hb

theorem solution :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (ξ : ZMod p), ξ ≠ 0 →
      ‖LLROPI.Shamir.fourier (LLROPI.Shamir.indicatorC S) ξ‖ ≤
          Real.sin (Real.pi * LLROPI.Shamir.density S) / ((p : ℝ) * Real.sin (Real.pi / p)) ∧
        |Real.sin (Real.pi * LLROPI.Shamir.density S) / ((p : ℝ) * Real.sin (Real.pi / p))
            - Real.sin (Real.pi * LLROPI.Shamir.density S) / Real.pi| ≤ C / (p : ℝ) ^ 2 :=
  ⟨1, fun p _ S ξ hξ => ⟨part1 p S ξ hξ, part2 p _⟩⟩
