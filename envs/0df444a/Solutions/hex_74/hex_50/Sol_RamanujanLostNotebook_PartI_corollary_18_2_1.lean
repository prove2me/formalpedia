-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_18_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T11:19:18.553552+00:00
-- url     : https://prove2.me/submissions/403cea8d-37b2-4d81-8b4b-a17e7ccd0c54

import Definitions.hex_07.hex_ac.Def_RamanujanLostNotebook_PartI_ch18_ch18TriangleCount
import Definitions.hex_5d.hex_e1.Def_RNotes_PartI_Chapter18_Entry_18_2_6
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_18_2_1`

Title: Six-triangle divisor-square formula.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Corollary 18.2.1, p. 400.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology

noncomputable section

private def c6T (j : ℕ) : ℕ := j * (j + 1) / 2

private lemma c6T_succ (j : ℕ) : c6T (j + 1) = c6T j + j + 1 := by
  unfold c6T
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring]
  omega

private lemma c6T_le (j : ℕ) : j ≤ c6T j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [c6T_succ]
    omega

private lemma c6T_inj : Function.Injective c6T := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro j
  rw [c6T_succ]
  omega

private def c6TriPS : PowerSeries ℂ := by
  classical
  exact PowerSeries.mk (fun m => if ∃ j : ℕ, c6T j = m then 1 else 0)

-- The polynomial cutoff agrees with the unrestricted triangular series
-- in every degree at most n; Cauchy products preserve that agreement.
private lemma c6_tri_count (n : ℕ) :
    (c6TriPS ^ 6).coeff n = (ch18TriangleCount 6 n : ℂ) := by
  classical
  let P : Polynomial ℤ := ∑ j ∈ Finset.range (n + 1),
    (Polynomial.X : Polynomial ℤ) ^ c6T j
  let Q : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ)
  have ha (m : ℕ) (hm : m ≤ n) : c6TriPS.coeff m = Q.coeff m := by
    have hc : P.coeff m = if ∃ j : ℕ, c6T j = m then 1 else 0 := by
      dsimp only [P]
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_X_pow]
      by_cases h : ∃ j : ℕ, c6T j = m
      · obtain ⟨j,hj⟩ := h
        have hjle := c6T_le j
        rw [if_pos ⟨j,hj⟩, Finset.sum_eq_single j]
        · simp [hj]
        · intro i hi hne
          exact if_neg (fun he => hne (c6T_inj (he.symm.trans hj.symm)))
        · intro hn
          exact (hn (Finset.mem_range.mpr (by omega))).elim
      · rw [if_neg h]
        exact Finset.sum_eq_zero (fun i hi => if_neg (fun he => h ⟨i,he.symm⟩))
    dsimp only [Q]
    rw [c6TriPS, PowerSeries.coeff_mk, PowerSeries.coeff_map,
      Polynomial.coeff_coe, hc]
    by_cases h : ∃ j : ℕ, c6T j = m <;> simp [h]
  have hp (k : ℕ) : ∀ m ≤ n, (c6TriPS ^ k).coeff m = (Q ^ k).coeff m := by
    induction k with
    | zero => intro m hm; simp
    | succ k ih =>
      intro m hm
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [ih ij.1 (by omega), ha ij.2 (by omega)]
  rw [hp 6 n le_rfl]
  dsimp only [Q]
  rw [← map_pow, PowerSeries.coeff_map, ← Polynomial.coe_pow, Polynomial.coeff_coe] <;> rfl

private def c6Eval (q : ℂ) (P : PowerSeries ℂ) (v : ℂ) : Prop :=
  HasSum (fun m : ℕ => P.coeff m * q ^ m) v

private lemma c6_eval_mul {q a b : ℂ} {P Q : PowerSeries ℂ}
    (hp : c6Eval q P a) (hq : c6Eval q Q b) : c6Eval q (P * Q) (a * b) :=
  RNotes.PartIII.Chapter06.Entry_6_4_3_Period.hasSum_coeff_mul643 P Q q a b hp hq

private lemma c6_eval_X (q : ℂ) (s : ℕ) : c6Eval q (PowerSeries.X ^ s) (q ^ s) := by
  unfold c6Eval
  have h : HasSum (fun n : ℕ => if n = s then q ^ s else 0) (q ^ s) :=
    hasSum_ite_eq s (q ^ s)
  apply h.congr_fun
  intro n
  by_cases hn : n = s
  · subst n
    simp [PowerSeries.coeff_X_pow]
  · simp [PowerSeries.coeff_X_pow, hn]

private lemma c6_eval_C (q a : ℂ) : c6Eval q (PowerSeries.C a) a := by
  unfold c6Eval
  have h : HasSum (fun n : ℕ => if n = 0 then a else 0) a := hasSum_ite_eq 0 a
  apply h.congr_fun
  intro n
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]

private lemma c6_eval_pow {q a : ℂ} {P : PowerSeries ℂ}
    (hp : c6Eval q P a) (k : ℕ) : c6Eval q (P ^ k) (a ^ k) := by
  induction k with
  | zero => simpa using c6_eval_X q 0
  | succ k ih => simpa only [pow_succ] using c6_eval_mul ih hp

private lemma c6_eval_tri (q : ℂ) (hq : ‖q‖ < 1) :
    c6Eval q c6TriPS (RNotes.PartI.Chapter18.psi q) := by
  classical
  have hs : Summable (fun j : ℕ => q ^ c6T j) := by
    apply (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded
    intro j
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (c6T_le j)
  have ht : HasSum (fun j : ℕ => q ^ c6T j) (RNotes.PartI.Chapter18.psi q) := hs.hasSum
  have he : HasSum (Function.extend c6T (fun j : ℕ => q ^ c6T j) 0)
      (RNotes.PartI.Chapter18.psi q) := (hasSum_extend_zero c6T_inj).2 ht
  unfold c6Eval
  apply he.congr_fun
  intro m
  rw [c6TriPS, PowerSeries.coeff_mk]
  by_cases h : ∃ j : ℕ, c6T j = m
  · obtain ⟨j,rfl⟩ := h
    rw [if_pos ⟨j,rfl⟩, c6T_inj.extend_apply, one_mul]
  · rw [if_neg h, zero_mul, Function.extend_apply' _ _ _ (show m ∉ Set.range c6T from h)] <;> rfl

private lemma c6_eval_expand (q : ℂ) (hq : ‖q‖ < 1) :
    c6Eval q (PowerSeries.expand 4 (by decide) c6TriPS)
      (RNotes.PartI.Chapter18.psi (q ^ 4)) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hi : Function.Injective (fun n : ℕ => 4 * n) := by
    intro a b hab
    change 4 * a = 4 * b at hab
    omega
  let fn : ℕ → ℂ := fun n => c6TriPS.coeff n * (q ^ 4) ^ n
  have hf : HasSum fn (RNotes.PartI.Chapter18.psi (q ^ 4)) := c6_eval_tri _ hq4
  have he : HasSum (Function.extend (fun n : ℕ => 4 * n) fn 0)
      (RNotes.PartI.Chapter18.psi (q ^ 4)) := (hasSum_extend_zero hi).2 hf
  unfold c6Eval
  apply he.congr_fun
  intro n
  rw [PowerSeries.coeff_expand]
  by_cases hn : 4 ∣ n
  · obtain ⟨k,rfl⟩ := hn
    rw [if_pos (dvd_mul_right 4 k), Nat.mul_div_cancel_left _ (by decide : 0 < 4),
      hi.extend_apply]
    simp [fn, pow_mul]
  · rw [if_neg hn, zero_mul]
    have hnr : n ∉ Set.range (fun k : ℕ => 4 * k) := by
      rintro ⟨k,rfl⟩
      exact hn (dvd_mul_right 4 k)
    rw [Function.extend_apply' _ _ _ hnr] <;> rfl

-- The two weights select odd factor pairs.  The first sign is attached
-- to the quotient, the second to the divisor.
private def c6Weight (b : Bool) (d j : ℕ) : ℂ :=
  if d % 2 = 1 ∧ j % 2 = 1 then (-1 : ℂ) ^ (if b then j / 2 else d / 2) else 0

private lemma c6_weight_norm (b : Bool) (d j : ℕ) : ‖c6Weight b d j‖ ≤ 1 := by
  unfold c6Weight
  split_ifs <;> simp [norm_pow]

private def c6Pair (b : Bool) (q : ℂ) (p : ℕ+ × ℕ+) : ℂ :=
  c6Weight b p.1 p.2 * ((p.1 : ℕ) : ℂ)^2 * q^((p.1 : ℕ) * (p.2 : ℕ))

private def c6Sigma (b : Bool) (N : ℕ) : ℂ :=
  ∑ d ∈ N.divisors, c6Weight b d (N / d) * (d : ℂ)^2

private def c6Row (b : Bool) (q : ℂ) (d : ℕ) : ℂ :=
  if d % 2 = 1 then
    if b then (d : ℂ)^2 * q^d / (1 + q^(2*d))
    else (-1 : ℂ)^(d/2) * (d : ℂ)^2 * q^d / (1 - q^(2*d))
  else 0

private lemma c6_pair_summable (b : Bool) (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (c6Pair b q) := by
  have hb : Summable (fun p : ℕ+ × ℕ+ =>
      ((p.1 : ℕ) : ℂ)^2 * q^((p.1 : ℕ) * (p.2 : ℕ))) := by
    simpa [mul_comm] using (summable_prod_mul_pow (𝕜 := ℂ) 2 hq).prod_symm
  apply hb.norm.of_norm_bounded
  intro p
  rw [c6Pair, mul_assoc, norm_mul]
  exact (mul_le_mul_of_nonneg_right (c6_weight_norm b p.1 p.2) (norm_nonneg _)).trans_eq
    (one_mul _)

-- Reindex a series supported on the positive odd integers.
private lemma c6_odd_tsum (f : ℕ → ℂ) (hf : ∀ j, j % 2 ≠ 1 → f j = 0) :
    (∑' j : ℕ+, f (j : ℕ)) = ∑' k : ℕ, f (2*k+1) := by
  rw [tsum_pnat_eq_tsum_of_eq_zero (hf 0 (by decide))]
  symm
  have hi : Function.Injective (fun k : ℕ => 2*k+1) := by
    intro a b hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega
  apply hi.tsum_eq
  intro j hj
  have hodd : j % 2 = 1 := by
    by_contra hn
    exact hj (hf j hn)
  refine ⟨j/2, ?_⟩
  change 2 * (j / 2) + 1 = j
  omega

private lemma c6_row (b : Bool) (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ) (hd0 : d ≠ 0) :
    (∑' j : ℕ+, c6Weight b d j * (d : ℂ)^2 * q^(d*(j:ℕ))) = c6Row b q d := by
  rw [c6_odd_tsum (fun j => c6Weight b d j * (d:ℂ)^2 * q^(d*j))
    (fun j hj => by simp [c6Weight,hj])]
  by_cases hd : d % 2 = 1
  · have hQ : ‖q^(2*d)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    cases b with
    | false =>
      calc
        _ = ∑' k : ℕ, (((-1:ℂ)^(d/2) * (d:ℂ)^2 * q^d) * (q^(2*d))^k) := by
          apply tsum_congr
          intro k
          simp only [c6Weight, hd, show (2*k+1)%2=1 by omega, and_self, if_true,
            if_neg (show (false : Bool) ≠ true by decide)]
          rw [show d*(2*k+1)=d+(2*d)*k by ring, pow_add q d ((2*d)*k),
            pow_mul q (2*d) k]
          ring
        _ = _ := by
          rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hQ]
          simp [c6Row, hd, div_eq_mul_inv]
    | true =>
      have hnQ : ‖-(q^(2*d))‖ < 1 := by simpa only [norm_neg] using hQ
      calc
        _ = ∑' k : ℕ, (((d:ℂ)^2 * q^d) * (-(q^(2*d)))^k) := by
          apply tsum_congr
          intro k
          simp only [c6Weight, hd, show (2*k+1)%2=1 by omega, and_self, if_true,
            if_pos (show (true : Bool) = true from rfl), show (2*k+1)/2=k by omega]
          rw [show d*(2*k+1)=d+(2*d)*k by ring, pow_add q d ((2*d)*k),
            pow_mul q (2*d) k,
            show -(q^(2*d))=(-1:ℂ)*q^(2*d) by ring, mul_pow (-1:ℂ) (q^(2*d)) k]
          ring
        _ = _ := by
          rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnQ]
          simp [c6Row, hd, sub_neg_eq_add, div_eq_mul_inv]
  · simp [c6Weight, c6Row, hd]

private lemma c6_pair_row (b : Bool) (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ+) :
    (∑' j : ℕ+, c6Pair b q (d,j)) = c6Row b q d :=
  c6_row b q hq d (Nat.ne_of_gt d.2)

private lemma c6_pair_fiber (b : Bool) (q : ℂ) (N : ℕ+) :
    (∑' p : Nat.divisorsAntidiagonal (N:ℕ),
      c6Pair b q (sigmaAntidiagonalEquivProd ⟨N,p⟩)) =
        c6Sigma b N * q^(N:ℕ) := by
  classical
  simp only [tsum_fintype, Finset.univ_eq_attach]
  change (∑ p ∈ (N:ℕ).divisorsAntidiagonal.attach,
      c6Weight b p.1.1 p.1.2 * (p.1.1:ℂ)^2 * q^(p.1.1*p.1.2)) = _
  rw [Finset.sum_attach (N:ℕ).divisorsAntidiagonal
    (fun p : ℕ × ℕ => c6Weight b p.1 p.2 * (p.1:ℂ)^2 * q^(p.1*p.2))]
  calc
    _ = ∑ p ∈ (N:ℕ).divisorsAntidiagonal,
        (c6Weight b p.1 p.2 * (p.1:ℂ)^2) * q^(N:ℕ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := by
      rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal
        (fun d j => c6Weight b d j * (d:ℂ)^2)] <;> rfl

private lemma c6_hasSum (b : Bool) (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ => c6Sigma b N * q^N)
      (∑' k : ℕ, c6Row b q (2*k+1)) := by
  classical
  have hk := c6_pair_summable b q hq
  have hs : Summable (fun p : Σ N : ℕ+, Nat.divisorsAntidiagonal (N:ℕ) =>
      c6Pair b q (sigmaAntidiagonalEquivProd p)) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hk
  have hp : Summable (fun N : ℕ+ => c6Sigma b N * q^(N:ℕ)) :=
    hs.sigma.congr (c6_pair_fiber b q)
  have hn : Summable (fun N : ℕ => c6Sigma b N * q^N) :=
    summable_pnat_iff_summable_nat.mp hp
  have hzero : c6Sigma b 0 * q^0 = 0 := by simp [c6Sigma]
  have hpnat : (∑' N : ℕ+, c6Sigma b N * q^(N:ℕ)) =
      ∑' N : ℕ, c6Sigma b N * q^N := by
    simpa only [hzero,zero_add] using tsum_zero_pnat_eq_tsum_nat hn
  have he : (∑' k : ℕ, c6Row b q (2*k+1)) = ∑' N : ℕ, c6Sigma b N * q^N := by
    calc
      _ = ∑' d : ℕ+, c6Row b q d :=
        (c6_odd_tsum (c6Row b q) (fun d hd => by simp [c6Row,hd])).symm
      _ = ∑' p : ℕ+ × ℕ+, c6Pair b q p := by
        rw [hk.tsum_prod]
        exact tsum_congr (fun d => (c6_pair_row b q hq d).symm)
      _ = ∑' p : Σ N : ℕ+, Nat.divisorsAntidiagonal (N:ℕ),
          c6Pair b q (sigmaAntidiagonalEquivProd p) :=
        (sigmaAntidiagonalEquivProd.tsum_eq (c6Pair b q)).symm
      _ = ∑' N : ℕ+, c6Sigma b N * q^(N:ℕ) := by
        rw [hs.tsum_sigma]
        exact tsum_congr (c6_pair_fiber b q)
      _ = _ := hpnat
  rw [he]
  exact hn.hasSum

-- Uniqueness of the convergent coefficient expansions at zero.
private lemma c6_series_unique (P Q : PowerSeries ℂ) (f : ℂ → ℂ)
    (hp : ∀ q : ℂ, ‖q‖ < 1 → c6Eval q P (f q))
    (hq : ∀ q : ℂ, ‖q‖ < 1 → c6Eval q Q (f q)) : P = Q := by
  let r : NNReal := ⟨(1/2 : ℝ), by norm_num⟩
  have habs : ‖(1/2:ℂ)‖ = (r:ℝ) := by
    change ‖(1/2:ℂ)‖ = (1/2:ℝ)
    norm_num [norm_div, Complex.norm_two]
  have hr : (r:ℝ) < 1 := by
    change (1/2:ℝ) < 1
    norm_num
  have hrpos : 0 < r := by
    change (0:ℝ) < (1/2:ℝ)
    norm_num
  have hb (A : PowerSeries ℂ) (hA : ∀ q : ℂ, ‖q‖ < 1 → c6Eval q A (f q)) :
      HasFPowerSeriesOnBall f
        (FormalMultilinearSeries.ofScalars ℂ (fun n => A.coeff n)) 0 (r : ENNReal) := by
    refine ⟨?_, ENNReal.coe_pos.mpr hrpos, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable_norm
      have h : HasSum (fun n : ℕ => A.coeff n * (1/2:ℂ)^n) (f (1/2)) :=
        hA (1/2) (by rw [habs]; exact hr)
      have hn : Summable (fun n : ℕ => ‖A.coeff n * (1/2:ℂ)^n‖) :=
        summable_norm_iff.mpr h.summable
      simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, habs] using hn
    · intro z hz
      have hz' : ‖z‖ < (r:ℝ) := by
        simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hz
      simpa only [c6Eval, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
        using hA z (hz'.trans hr)
  have he := (hb P hp).hasFPowerSeriesAt.eq_formalMultilinearSeries (hb Q hq).hasFPowerSeriesAt
  apply PowerSeries.ext
  intro n
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using hc

private def c6Left : PowerSeries ℂ :=
  PowerSeries.C 16 * PowerSeries.X^3 * (PowerSeries.expand 4 (by decide) c6TriPS)^6

private def c6Right : PowerSeries ℂ :=
  PowerSeries.mk (fun N => c6Sigma true N - c6Sigma false N)

private def c6Function (q : ℂ) : ℂ :=
  16 * q^3 * RNotes.PartI.Chapter18.psi (q^4)^6

private lemma c6_left_eval (q : ℂ) (hq : ‖q‖ < 1) :
    c6Eval q c6Left (c6Function q) :=
  c6_eval_mul (c6_eval_mul (c6_eval_C q 16) (c6_eval_X q 3))
    (c6_eval_pow (c6_eval_expand q hq) 6)

private lemma c6_right_eval (q : ℂ) (hq : ‖q‖ < 1) :
    c6Eval q c6Right (c6Function q) := by
  have hA : (∑' k : ℕ, c6Row true q (2*k+1)) =
      ∑' k : ℕ, (2*k+1 : ℕ)^2 * q^(2*k+1) / (1+(q^2)^(2*k+1)) := by
    apply tsum_congr
    intro k
    simp only [c6Row, show (2*k+1)%2=1 by omega, if_true,
      if_pos (show (true : Bool) = true from rfl)]
    rw [pow_mul q 2 (2*k+1)] <;> push_cast <;> ring
  have hB : (∑' k : ℕ, c6Row false q (2*k+1)) =
      ∑' k : ℕ, (-1:ℂ)^k * (2*k+1 : ℕ)^2 * q^(2*k+1) / (1-(q^2)^(2*k+1)) := by
    apply tsum_congr
    intro k
    simp only [c6Row, show (2*k+1)%2=1 by omega, if_true,
      if_neg (show (false : Bool) ≠ true by decide), show (2*k+1)/2=k by omega]
    rw [pow_mul q 2 (2*k+1)] <;> push_cast <;> ring
  have hq2 : RNotes.PartI.Chapter18.printedDomain (q^2) := by
    change ‖q^2‖ < 1
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h := RNotes.PartI.Chapter18.Entry_18_2_6.entry_18_2_6 (q^2) q ⟨hq2,rfl⟩
  change q^3 * RNotes.PartI.Chapter18.psi ((q^2)^2)^6 =
    (1/16:ℂ) * (∑' k : ℕ, (2*k+1 : ℕ)^2*q^(2*k+1)/(1+(q^2)^(2*k+1))) -
    (1/16:ℂ) * (∑' k : ℕ, (-1:ℂ)^k*(2*k+1 : ℕ)^2*q^(2*k+1)/(1-(q^2)^(2*k+1))) at h
  rw [← hA, ← hB, ← pow_mul q 2 2] at h
  have he : (∑' k : ℕ, c6Row true q (2*k+1)) -
      (∑' k : ℕ, c6Row false q (2*k+1)) = c6Function q := by
    unfold c6Function
    linear_combination -(16:ℂ)*h
  unfold c6Eval
  rw [← he]
  apply ((c6_hasSum true q hq).sub (c6_hasSum false q hq)).congr_fun
  intro N
  rw [c6Right, PowerSeries.coeff_mk, sub_mul]

private lemma c6_left_coeff (n : ℕ) :
    c6Left.coeff (4*n+3) = 16 * (c6TriPS^6).coeff n := by
  unfold c6Left
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul,
    ← map_pow, PowerSeries.coeff_expand_mul]

private lemma c6_sign (k : ℕ) :
    (-1:ℂ)^k = if k%2=0 then 1 else -1 := by
  calc
    _ = (-1:ℂ)^(2*(k/2)+k%2) := by
      congr 1
      omega
    _ = _ := by
      rw [pow_add, pow_mul (-1:ℂ) 2 (k/2)]
      simp only [show (-1:ℂ)^2=1 by norm_num, one_pow, one_mul]
      have hk := Nat.mod_lt k (by decide : 0 < 2)
      interval_cases h : k%2 <;> norm_num [h]

private lemma c6_weight_diff (n d : ℕ) (hd : d ∈ (4*n+3).divisors) :
    c6Weight true d ((4*n+3)/d) * (d:ℂ)^2 -
      c6Weight false d ((4*n+3)/d) * (d:ℂ)^2 =
    2 * (if d%4=3 then (d:ℂ)^2 else 0) -
      2 * (if d%4=1 then (d:ℂ)^2 else 0) := by
  let j := (4*n+3)/d
  have hprod : d*j = 4*n+3 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hm : (d%4*(j%4))%4 = 3 := by
    rw [← Nat.mul_mod, hprod]
    omega
  have hdlt := Nat.mod_lt d (by decide : 0 < 4)
  have hjlt := Nat.mod_lt j (by decide : 0 < 4)
  have hda : d/2%2 = (d%4)/2 := by omega
  have hja : j/2%2 = (j%4)/2 := by omega
  change c6Weight true d j * (d:ℂ)^2 - c6Weight false d j * (d:ℂ)^2 = _
  interval_cases hd4 : d%4 <;> interval_cases hj4 : j%4 <;> norm_num [hd4,hj4] at hm
  all_goals
    have hd2 : d%2=1 := by omega
    have hj2 : j%2=1 := by omega
    norm_num [c6Weight, hd2, hj2, c6_sign, hda, hja, hd4, hj4] <;> ring

private lemma c6_sigma_diff (n : ℕ) :
    c6Sigma true (4*n+3) - c6Sigma false (4*n+3) =
      2 * (∑ d ∈ (4*n+3).divisors, if d%4=3 then (d:ℂ)^2 else 0) -
      2 * (∑ d ∈ (4*n+3).divisors, if d%4=1 then (d:ℂ)^2 else 0) := by
  unfold c6Sigma
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  exact c6_weight_diff n d hd

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped BigOperators Topology
theorem solution (n : ℕ) :
    (ch18TriangleCount 6 n : ℚ) =
      (1 / 8 : ℚ) * (∑ d ∈ Nat.divisors (4 * n + 3),
        if d % 4 = 3 then (d : ℚ) ^ 2 else 0) -
      (1 / 8 : ℚ) * (∑ d ∈ Nat.divisors (4 * n + 3),
        if d % 4 = 1 then (d : ℚ) ^ 2 else 0) := by
  classical
  have he := c6_series_unique c6Left c6Right c6Function c6_left_eval c6_right_eval
  have hc := congrArg (fun p : PowerSeries ℂ => p.coeff (4*n+3)) he
  rw [c6_left_coeff, c6_tri_count, c6Right, PowerSeries.coeff_mk, c6_sigma_diff] at hc
  have hcast (d r : ℕ) :
      ((if d % 4 = r then (d : ℚ) ^ 2 else 0 : ℚ) : ℂ) =
        (if d % 4 = r then (d : ℂ) ^ 2 else 0) := by
    split_ifs <;> push_cast <;> rfl
  apply (Rat.cast_injective (α := ℂ))
  push_cast
  simp only [hcast]
  linear_combination (1/16:ℂ)*hc
