-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_13_8_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:06:10.825488+00:00
-- url     : https://prove2.me/submissions/6c598f39-b1b9-4154-b6c9-8038decb5de8

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_2d.hex_8f.Def_RNotes_P2M_PartI_theorem_13_8_1_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_8_1`

Title: Polynomial approximants converge to partial theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.8.1, p. 298, eq. (13.8.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter Asymptotics
open scoped Topology

noncomputable section

/-- The finite q-binomial expansion of the product in `ch13P`. -/
private theorem t1381_expansion (q a : ℂ) (n j : ℕ) (hj : j ≤ n) :
    ∏ h ∈ Finset.Ico j n, (1 + a * q ^ (2 * h + 1)) =
      ∑ k ∈ Finset.range (n - j + 1),
        RNotes.Upstream.gaussianBinomial (q^2) (n - j) k * (q^2) ^ (k * (k - 1) / 2) *
          (a * q ^ (2 * j + 1)) ^ k := by
  rw [Finset.prod_Ico_eq_prod_range]
  have hprod : (∏ i ∈ Finset.range (n - j), (1 + a * q ^ (2 * (j + i) + 1))) =
      RNotes.Upstream.finiteQPoch (-(a * q ^ (2 * j + 1))) (q^2) (n - j) := by
    rw [RNotes.finiteQPoch_eq_qPochhammerFactor_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [RNotes.qPochhammerFactor]
    have hpow : q ^ (2 * (j + i) + 1) = q ^ (2 * j + 1) * (q^2)^i := by
      rw [show 2 * (j + i) + 1 = (2 * j + 1) + 2 * i by ring, pow_add, pow_mul]
    rw [hpow]
    ring
  rw [hprod, RNotes.Upstream.finiteQPoch_qBinomialExpansion]
  apply Finset.sum_congr rfl
  intro k hk
  have hsign : (-1 : ℂ) ^ k * (-(a * q ^ (2 * j + 1))) ^ k = (a * q ^ (2 * j + 1)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [mul_assoc, hsign]

/-- The exponent identity behind the double-series expansion. -/
private theorem t1381_exp_nat (j k : ℕ) :
    2 * j + 2 * (k * (k - 1) / 2) + (2 * j + 1) * k = 2 * (j * (k + 1)) + k * k := by
  rw [Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)]
  have hk : k + k * (k - 1) = k * k := by
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  calc
    2 * j + k * (k - 1) + (2 * j + 1) * k = 2 * j + (k + k * (k - 1)) + 2 * j * k := by ring
    _ = 2 * j + k * k + 2 * j * k := by rw [hk]
    _ = 2 * (j * (k + 1)) + k * k := by ring

/-- The q-power identity behind the double-series expansion. -/
private theorem t1381_exponent (q a : ℂ) (j k : ℕ) :
    q ^ (2 * j) * (q^2) ^ (k * (k - 1) / 2) * (a * q ^ (2 * j + 1)) ^ k =
      (q^2) ^ (j * (k + 1)) * q ^ (k * k) * a ^ k := by
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
  rw [show q ^ (2 * j) * q ^ (2 * (k * (k - 1) / 2)) * (a ^ k * q ^ ((2 * j + 1) * k))
      = a ^ k * (q ^ (2 * j) * q ^ (2 * (k * (k - 1) / 2)) * q ^ ((2 * j + 1) * k)) by ring]
  rw [← pow_add, ← pow_add]
  rw [show 2 * j + 2 * (k * (k - 1) / 2) + (2 * j + 1) * k = 2 * (j * (k + 1)) + k * k from
    t1381_exp_nat j k]
  rw [pow_add]
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Asymptotics
open scoped Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) :
    Summable (fun j : ℕ => a ^ j * q ^ (j * j)) ∧
    Filter.Tendsto (fun n : ℕ => ch13P q n a) Filter.atTop (nhds (ch13Partial q a)) := by
  have hx : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  constructor
  · obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖a‖ + 1) by positivity) hq
    have hJ' : ‖a‖ * ‖q‖ ^ J < 1 := by
      rcases eq_or_ne a 0 with ha | ha
      · simp [ha]
      · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have h1 : ‖a‖ * ‖q‖ ^ J < ‖a‖ * (1 / (‖a‖ + 1)) :=
          mul_lt_mul_of_pos_left hJ hapos
        have h2 : ‖a‖ * (1 / (‖a‖ + 1)) < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith [norm_nonneg a]
        linarith
    have hgeom : Summable (fun j : ℕ => (‖a‖ * ‖q‖ ^ J) ^ j) :=
      summable_geometric_of_lt_one (mul_nonneg (norm_nonneg a) (pow_nonneg (norm_nonneg q) J)) hJ'
    refine Summable.of_norm_bounded_eventually_nat hgeom ?_
    filter_upwards [eventually_ge_atTop J] with j hj
    rw [norm_mul, norm_pow, norm_pow]
    have hjj : J * j ≤ j * j := Nat.mul_le_mul_right j hj
    have hqpow : ‖q‖ ^ (j * j) ≤ ‖q‖ ^ (J * j) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le hjj
    have hpow : ‖q‖ ^ (J * j) = (‖q‖ ^ J) ^ j := by rw [pow_mul]
    calc ‖a‖ ^ j * ‖q‖ ^ (j * j) ≤ ‖a‖ ^ j * (‖q‖ ^ J) ^ j :=
          mul_le_mul_of_nonneg_left (hqpow.trans_eq hpow) (pow_nonneg (norm_nonneg a) j)
      _ = (‖a‖ * ‖q‖ ^ J) ^ j := by rw [mul_pow]
  · -- The Tendsto conjunct.
    let x : ℂ := q^2
    let G : ℕ → ℕ → ℂ := fun n j => RNotes.Upstream.gaussianBinomial x n j
    let s : ℕ → ℂ := fun m => RNotes.Upstream.finiteQPoch x x m
    let L : ℂ := RNotes.qPochhammerInfinity x x
    let f : ℕ → ℕ × ℕ → ℂ := fun n p =>
      G n p.1 * G (n - p.1) p.2 * x ^ (p.1 * (p.2 + 1)) * q ^ (p.2 * p.2) * a ^ p.2
    let g : ℕ × ℕ → ℂ := fun p =>
      x ^ (p.1 * (p.2 + 1)) * q ^ (p.2 * p.2) * a ^ p.2 / (s p.1 * s p.2)
    obtain ⟨B, hB⟩ := t1381_uniform_bound x hx
    let bound : ℕ × ℕ → ℝ := fun p => B^2 * ‖x‖ ^ p.1 * (‖q‖ ^ (p.2 * p.2) * ‖a‖ ^ p.2)
    -- The finite double-sum form of `ch13P`.
    have hch13P_fin : ∀ n, ch13P q n a =
        L * ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1), f n (j, k) := by
      intro n
      unfold ch13P
      simp only [G, x, f, L]
      simp only [t1381_gauss_eq]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by
        simp only [Finset.mem_range] at hj
        omega
      rw [t1381_expansion q a n j hjn]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [show (RNotes.Upstream.gaussianBinomial (q^2) n j * q ^ (2 * j)) *
          (RNotes.Upstream.gaussianBinomial (q^2) (n - j) k * (q^2) ^ (k * (k - 1) / 2) *
            (a * q ^ (2 * j + 1)) ^ k)
          = RNotes.Upstream.gaussianBinomial (q^2) n j *
            RNotes.Upstream.gaussianBinomial (q^2) (n - j) k *
            (q ^ (2 * j) * (q^2) ^ (k * (k - 1) / 2) * (a * q ^ (2 * j + 1)) ^ k) by ring]
      rw [t1381_exponent]
      rw [show qPochInf (q^2) (q^2) = RNotes.qPochhammerInfinity (q^2) (q^2) from rfl]
      ring
    -- The tsum form of `ch13P`.
    have hch13P : ∀ n, ch13P q n a = L * ∑' p : ℕ × ℕ, f n p := by
      intro n
      rw [hch13P_fin n]
      congr 1
      rw [tsum_eq_sum (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1)) (fun p hp => by
        obtain ⟨j, k⟩ := p
        simp only [Finset.mem_product, Finset.mem_range] at hp
        rw [not_and_or] at hp
        simp only [not_lt] at hp
        rcases hp with hjn | hkn
        · simp only [f, G]
          rw [RNotes.Upstream.gaussianBinomial_eq_zero_of_lt (q^2) (by omega)]
          ring
        · simp only [f, G]
          rw [RNotes.Upstream.gaussianBinomial_eq_zero_of_lt (q^2)
            (lt_of_le_of_lt (Nat.sub_le n j) (by omega))]
          ring)]
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by
        simp only [Finset.mem_range] at hj
        omega
      have hsub : Finset.range (n - j + 1) ⊆ Finset.range (n + 1) := by
        intro k hk
        simp only [Finset.mem_range] at hk ⊢
        omega
      exact Finset.sum_subset hsub (by
        intro k hk hknot
        have hkn : n - j < k := by
          simp only [Finset.mem_range, not_lt] at hknot
          omega
        simp only [f, G]
        rw [RNotes.Upstream.gaussianBinomial_eq_zero_of_lt (q^2) hkn]
        ring)
    -- The dominating series is summable.
    have hbound : Summable bound := by
      have hgeom : Summable (fun j : ℕ => B^2 * ‖x‖^j) :=
        (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left (B^2)
      have h := hgeom.mul_of_nonneg (t1381_summable_norm q a hq)
        (fun j => mul_nonneg (sq_nonneg B) (pow_nonneg (norm_nonneg x) j))
        (fun k => mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg a) _))
      simpa only [bound] using h
    -- The uniform bound on the summands.
    have hbound_f : ∀ n p, ‖f n p‖ ≤ bound p := by
      intro n p
      obtain ⟨j, k⟩ := p
      have hA : ‖RNotes.Upstream.gaussianBinomial x n j‖ ≤ B := hB n j
      have hC : ‖RNotes.Upstream.gaussianBinomial x (n-j) k‖ ≤ B := hB (n-j) k
      have hvu : ‖x‖^(j*(k+1)) ≤ ‖x‖^j :=
        pow_le_pow_of_le_one (norm_nonneg x) hx.le (Nat.le_mul_of_pos_right j (by omega))
      have hw : 0 ≤ ‖q‖^(k*k) * ‖a‖^k :=
        mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg a) _)
      have h1 : ‖RNotes.Upstream.gaussianBinomial x n j‖ *
          ‖RNotes.Upstream.gaussianBinomial x (n-j) k‖ ≤ B * B :=
        mul_le_mul hA hC (norm_nonneg _) (le_trans (norm_nonneg _) hA)
      have h2 : ‖RNotes.Upstream.gaussianBinomial x n j‖ *
          ‖RNotes.Upstream.gaussianBinomial x (n-j) k‖ * ‖x‖^(j*(k+1)) ≤ B * B * ‖x‖^j :=
        mul_le_mul h1 hvu (pow_nonneg (norm_nonneg x) _)
          (mul_nonneg (le_trans (norm_nonneg _) hA) (le_trans (norm_nonneg _) hC))
      calc
        ‖f n (j, k)‖
            = (‖RNotes.Upstream.gaussianBinomial x n j‖ *
                ‖RNotes.Upstream.gaussianBinomial x (n-j) k‖ * ‖x‖^(j*(k+1))) *
                (‖q‖^(k*k) * ‖a‖^k) := by
                simp only [f, G]
                simp only [norm_mul, norm_pow]
                ring
        _ ≤ (B * B * ‖x‖^j) * (‖q‖^(k*k) * ‖a‖^k) :=
            mul_le_mul_of_nonneg_right h2 hw
        _ = bound (j, k) := by
            simp only [bound]
            ring
    -- The pointwise limit of the summands.
    have hpoint : ∀ p : ℕ × ℕ, Tendsto (fun n => f n p) atTop (𝓝 (g p)) := by
      intro p
      obtain ⟨j, k⟩ := p
      have hsj : s j ≠ 0 := by
        simp only [s, x]
        exact RNotes.finiteEulerPochhammer_ne_zero (q^2) hx j
      have hsk : s k ≠ 0 := by
        simp only [s, x]
        exact RNotes.finiteEulerPochhammer_ne_zero (q^2) hx k
      have h1 : Tendsto (fun n => G n j) atTop (𝓝 ((s j)⁻¹)) := by
        simp only [G, s, x]
        exact t1381_pointwise (q^2) hx j
      have h2 : Tendsto (fun n => G (n - j) k) atTop (𝓝 ((s k)⁻¹)) := by
        simp only [G, s, x]
        exact (t1381_pointwise (q^2) hx k).comp (tendsto_sub_atTop_nat j)
      have hconst : Tendsto (fun n : ℕ => x^(j*(k+1)) * q^(k*k) * a^k) atTop
          (𝓝 (x^(j*(k+1)) * q^(k*k) * a^k)) := tendsto_const_nhds
      have hlim : Tendsto (fun n => G n j * G (n-j) k * x^(j*(k+1)) * q^(k*k) * a^k) atTop
          (𝓝 ((s j)⁻¹ * (s k)⁻¹ * x^(j*(k+1)) * q^(k*k) * a^k)) := by
        have h := (h1.mul h2).mul hconst
        simpa only [mul_assoc] using h
      have hval : (s j)⁻¹ * (s k)⁻¹ * x^(j*(k+1)) * q^(k*k) * a^k = g (j,k) := by
        simp only [g]
        rw [div_eq_mul_inv, mul_inv]
        ring
      rw [hval] at hlim
      simpa only [f] using hlim
    -- Tannery's theorem.
    have htannery : Tendsto (fun n => ∑' p : ℕ × ℕ, f n p) atTop (𝓝 (∑' p : ℕ × ℕ, g p)) := by
      exact tendsto_tsum_of_dominated_convergence hbound hpoint (Filter.Eventually.of_forall hbound_f)
    -- Identify the limit with `ch13Partial q a`.
    have hlim : L * ∑' p : ℕ × ℕ, g p = ch13Partial q a := by
      obtain ⟨C, hC⟩ := t1381_inv_bound x hx
      have hL_ne : L ≠ 0 := by
        simp only [L, x]
        exact RNotes.eulerPochhammerInfinity_ne_zero (q^2) hx
      have hs : ∀ m, s m ≠ 0 := by
        intro m
        simp only [s, x]
        exact RNotes.finiteEulerPochhammer_ne_zero (q^2) hx m
      -- A uniform bound on `g`.
      have hg_bound : ∀ j k, ‖g (j,k)‖ ≤ C^2 * ‖x‖^j * (‖q‖^(k*k) * ‖a‖^k) := by
        intro j k
        have hsj : 0 < ‖s j‖ := norm_pos_iff.mpr (hs j)
        have hsk : 0 < ‖s k‖ := norm_pos_iff.mpr (hs k)
        have hCj : 1 / ‖s j‖ ≤ C := by
          rw [one_div, ← norm_inv]
          exact hC j
        have hCk : 1 / ‖s k‖ ≤ C := by
          rw [one_div, ← norm_inv]
          exact hC k
        have hvu : ‖x‖^(j*(k+1)) ≤ ‖x‖^j :=
          pow_le_pow_of_le_one (norm_nonneg x) hx.le (Nat.le_mul_of_pos_right j (by omega))
        have hq0 : 0 ≤ ‖q‖^(k*k) * ‖a‖^k :=
          mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg a) _)
        calc
          ‖g (j,k)‖
              = (‖x‖^(j*(k+1)) * ‖q‖^(k*k) * ‖a‖^k) / (‖s j‖ * ‖s k‖) := by
                  simp only [g]
                  simp only [norm_div, norm_mul, norm_pow]
          _ = (‖x‖^(j*(k+1)) * (‖q‖^(k*k) * ‖a‖^k)) * (1/‖s j‖) * (1/‖s k‖) := by
                  field_simp [hsj.ne', hsk.ne']
          _ ≤ (‖x‖^j * (‖q‖^(k*k) * ‖a‖^k)) * C * C := by
                  have h1 : ‖x‖^(j*(k+1)) * (‖q‖^(k*k) * ‖a‖^k) ≤
                      ‖x‖^j * (‖q‖^(k*k) * ‖a‖^k) :=
                    mul_le_mul_of_nonneg_right hvu hq0
                  have h2 : (‖x‖^(j*(k+1)) * (‖q‖^(k*k) * ‖a‖^k)) * (1/‖s j‖) ≤
                      (‖x‖^j * (‖q‖^(k*k) * ‖a‖^k)) * C :=
                    mul_le_mul h1 hCj (by positivity)
                      (mul_nonneg (pow_nonneg (norm_nonneg x) _) hq0)
                  calc
                    (‖x‖^(j*(k+1)) * (‖q‖^(k*k) * ‖a‖^k)) * (1/‖s j‖) * (1/‖s k‖)
                        = ((‖x‖^(j*(k+1)) * (‖q‖^(k*k) * ‖a‖^k)) * (1/‖s j‖)) * (1/‖s k‖) := by ring
                    _ ≤ ((‖x‖^j * (‖q‖^(k*k) * ‖a‖^k)) * C) * (1/‖s k‖) :=
                          mul_le_mul_of_nonneg_right h2 (by positivity)
                    _ = (‖x‖^j * (‖q‖^(k*k) * ‖a‖^k)) * C * (1/‖s k‖) := by ring
                    _ ≤ (‖x‖^j * (‖q‖^(k*k) * ‖a‖^k)) * C * C :=
                          mul_le_mul_of_nonneg_left hCk
                            (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) _) hq0)
                              (le_trans (by positivity) hCj))
          _ = C^2 * ‖x‖^j * (‖q‖^(k*k) * ‖a‖^k) := by ring
      have hg_summable : Summable g := by
        have hgeom : Summable (fun j : ℕ => C^2 * ‖x‖^j) :=
          (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left (C^2)
        have hbound' : Summable (fun p : ℕ × ℕ => C^2 * ‖x‖^p.1 * (‖q‖^(p.2*p.2) * ‖a‖^p.2)) :=
          hgeom.mul_of_nonneg (t1381_summable_norm q a hq)
            (fun j => mul_nonneg (sq_nonneg C) (pow_nonneg (norm_nonneg x) j))
            (fun k => mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg a) _))
        exact hbound'.of_norm_bounded (fun p => by
          obtain ⟨j,k⟩ := p
          exact hg_bound j k)
      have hF_inner : ∀ j, Summable (fun k => g (j,k)) := by
        intro j
        have hgeom : Summable (fun k : ℕ => (C^2 * ‖x‖^j) * (‖q‖^(k*k) * ‖a‖^k)) :=
          (t1381_summable_norm q a hq).mul_left (C^2 * ‖x‖^j)
        exact hgeom.of_norm_bounded (fun k => by
          have := hg_bound j k
          simpa only [mul_assoc, mul_comm, mul_left_comm] using this)
      have hF_inner' : ∀ k, Summable (fun j => g (j,k)) := by
        intro k
        have hgeom : Summable (fun j : ℕ => (C^2 * (‖q‖^(k*k) * ‖a‖^k)) * ‖x‖^j) :=
          (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left (C^2 * (‖q‖^(k*k) * ‖a‖^k))
        exact hgeom.of_norm_bounded (fun j => by
          have := hg_bound j k
          simpa only [mul_assoc, mul_comm, mul_left_comm] using this)
      have hprod : ∑' p : ℕ × ℕ, g p = ∑' j, ∑' k, g (j,k) := by
        simpa only using Summable.tsum_prod hg_summable
      have hcomm : ∑' k, ∑' j, g (j,k) = ∑' j, ∑' k, g (j,k) := by
        simpa only [Function.uncurry] using
          (Summable.tsum_comm' (f := fun j k => g (j,k))
            (by change Summable (fun p : ℕ × ℕ => g p); exact hg_summable) hF_inner hF_inner')
      have hinner : ∀ k, ∑' j, g (j,k) = q^(k*k) * a^k / L := by
        intro k
        have hz : ‖x^(k+1)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg x) hx (by omega)
        have hqbin : ∑' j, x^(j*(k+1)) / s j = s k / L := by
          have h1 : RNotes.qBinomialSeries 0 x (x^(k+1)) = ∑' j, x^(j*(k+1)) / s j := by
            unfold RNotes.qBinomialSeries RNotes.qBinomialTerm RNotes.qBinomialCoefficient
            apply tsum_congr
            intro j
            simp only [s]
            have hq0 : RNotes.Upstream.finiteQPoch 0 x j = 1 := by
              induction j with
              | zero => simp
              | succ j ih => rw [RNotes.Upstream.finiteQPoch_succ, ih]; simp
            rw [hq0, ← pow_mul, show (k+1)*j = j*(k+1) by ring]
            ring
          rw [← h1]
          rw [RNotes.qBinomialTheorem 0 x (x^(k+1)) hx hz]
          have hL0 : RNotes.qPochhammerInfinity 0 x = 1 := by
            unfold RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
            simp
          have hshift := RNotes.qPochhammerInfinity_eq_finite_mul_shift x x hx k
          have hxpow : x * x^k = x^(k+1) := by
            rw [pow_succ]
            ring
          have hqinf : RNotes.qPochhammerInfinity (x^(k+1)) x = L / s k := by
            rw [eq_div_iff (hs k)]
            simp only [L, s]
            rw [← hxpow, mul_comm]
            exact hshift.symm
          rw [zero_mul, hL0, hqinf]
          field_simp [hs k, hL_ne]
        have hfactor : ∀ j, g (j,k) = (q^(k*k) * a^k / s k) * (x^(j*(k+1)) / s j) := by
          intro j
          simp only [g]
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          ring
        rw [show (∑' j, g (j,k)) = ∑' j, (q^(k*k) * a^k / s k) * (x^(j*(k+1)) / s j) from by
          apply tsum_congr; intro j; exact hfactor j]
        rw [tsum_mul_left]
        rw [hqbin]
        field_simp [hs k, hL_ne]
      have hsum : ∑' p : ℕ × ℕ, g p = (1/L) * ch13Partial q a := by
        rw [hprod.trans hcomm.symm]
        simp only [hinner]
        rw [ch13Partial, ← tsum_mul_left]
        apply tsum_congr
        intro k
        ring
      rw [hsum]
      field_simp [hL_ne]
    -- Finish.
    have htendsto : Tendsto (fun n => ch13P q n a) atTop (𝓝 (ch13Partial q a)) := by
      have h1 : Tendsto (fun n => L * ∑' p : ℕ × ℕ, f n p) atTop (𝓝 (L * ∑' p : ℕ × ℕ, g p)) :=
        tendsto_const_nhds.mul htannery
      rw [hlim] at h1
      refine h1.congr' ?_
      filter_upwards with n
      exact (hch13P n).symm
    exact htendsto
