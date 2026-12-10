-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:12.007509+00:00
-- url     : https://prove2.me/submissions/7f5c9f72-f73f-41ec-8d2e-388e7db09109

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_4`

Title: Special continued fraction 4.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.4, p. 151, eq. (6.2.27).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

private abbrev c624H (c b q : ℂ) (n : ℕ) : ℂ :=
  Entry_1_6_1.affinePochhammer c b q n

private abbrev c624D (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q q n

private abbrev c624Tri (n : ℕ) : ℕ :=
  RNotesQseries.triangular n

-- Affine-product coefficients, regular even when either parameter vanishes.
private def c624T (c b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ)^n * c624H c b q n * q^(c624Tri n) / c624D q n

private def c624R (c b q : ℂ) : ℂ :=
  ∑' n : ℕ, c624T c b q n

private lemma c624_H_zero (c b q : ℂ) : c624H c b q 0 = 1 := by
  simp [c624H, Entry_1_6_1.affinePochhammer]

private lemma c624_H_succ (c b q : ℂ) (n : ℕ) :
    c624H c b q (n+1) = c624H c b q n * (c-b*q^n) :=
  Entry_1_6_1.affinePochhammer_succ c b q n

private lemma c624_H_head (c b q : ℂ) (n : ℕ) :
    c624H c b q (n+1) = (c-b)*c624H c (b*q) q n := by
  induction n with
  | zero => simp [c624_H_succ, c624_H_zero]
  | succ n ih =>
    rw [c624_H_succ c b q (n+1), ih, c624_H_succ c (b*q) q n,
      pow_succ q n]
    ring

private lemma c624_H_scale (c b q : ℂ) (n : ℕ) :
    c624H (c*q) (b*q) q n = q^n*c624H c b q n := by
  induction n with
  | zero => simp [c624_H_zero]
  | succ n ih =>
    rw [c624_H_succ (c*q) (b*q) q n, ih, c624_H_succ c b q n,
      pow_succ q n]
    ring

private lemma c624_tri_succ (n : ℕ) :
    c624Tri (n+1) = c624Tri n+(n+1) :=
  RNotesQseries.triangular_succ n

private lemma c624_D_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c624D q n ≠ 0 :=
  finiteEulerPochhammer_ne_zero q hq n

private lemma c624_factor_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    1-q^(n+1) ≠ 0 := by
  have h : ‖q^(n+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  intro hz
  rw [(sub_eq_zero.mp hz).symm] at h
  simpa using h

private lemma c624_D_succ (q : ℂ) (n : ℕ) :
    c624D q (n+1) = c624D q n*(1-q^(n+1)) := by
  rw [show c624D q (n+1) = c624D q n*(1-q*q^n) from
    Upstream.finiteQPoch_succ q q n, pow_succ' q n]

private lemma c624_T_zero (c b q : ℂ) : c624T c b q 0=1 := by
  simp [c624T, c624_H_zero, c624Tri, c624D, Upstream.finiteQPoch_zero]

private lemma c624_H_bound (c b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖c624H c b q n‖ ≤ (‖c‖+‖b‖)^n := by
  induction n with
  | zero => simp [c624_H_zero]
  | succ n ih =>
    rw [c624_H_succ, norm_mul, pow_succ]
    apply mul_le_mul ih _ (norm_nonneg _) (by positivity)
    calc
      ‖c-b*q^n‖ ≤ ‖c‖+‖b*q^n‖ := norm_sub_le _ _
      _ = ‖c‖+‖b‖*‖q‖^n := by rw [norm_mul,norm_pow]
      _ ≤ ‖c‖+‖b‖ := by
        have hqpow : ‖q‖^n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        have h := mul_le_mul_of_nonneg_left hqpow (norm_nonneg b)
        rw [mul_one] at h
        linarith only [h]

private lemma c624_T_bound (c b q : ℂ) (hq : ‖q‖ < 1) (C K : ℝ)
    (hC : ∀ n, ‖(c624D q n)⁻¹‖ ≤ C) (hK : ‖c‖+‖b‖ ≤ K) (n : ℕ) :
    ‖c624T c b q n‖ ≤ C*(K^n*‖q^(c624Tri n)‖) := by
  have hK0 : 0 ≤ K := (by positivity : 0 ≤ ‖c‖+‖b‖).trans hK
  have hH : ‖c624H c b q n‖ ≤ K^n :=
    (c624_H_bound c b q hq n).trans
      (pow_le_pow_left₀ (by positivity) hK n)
  have he : ‖c624T c b q n‖ =
      ‖c624H c b q n‖*‖q^(c624Tri n)‖*‖(c624D q n)⁻¹‖ := by
    simp only [c624T, div_eq_mul_inv, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
  rw [he]
  calc
    _ ≤ (K^n*‖q^(c624Tri n)‖)*C :=
      mul_le_mul (mul_le_mul_of_nonneg_right hH (norm_nonneg _)) (hC n)
        (norm_nonneg _) (mul_nonneg (pow_nonneg hK0 n) (norm_nonneg _))
    _ = _ := by ring

private lemma c624_summable (c b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (c624T c b q) := by
  obtain ⟨C,hC⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
    (eulerPochhammerInfinity_ne_zero q hq)
  have hm := (EntirePochSeries.summable_pow_mul_triangular
    (‖c‖+‖b‖) q (by positivity) hq).mul_left C
  exact hm.of_norm_bounded (c624_T_bound c b q hq C (‖c‖+‖b‖) hC le_rfl)

-- The two consecutive shifts are proved directly at the term level.
private lemma c624_T_odd (c b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c624T c b q (n+1)-c624T c (b*q) q (n+1) =
      b*q*c624T (c*q) (b*q^2) q n := by
  unfold c624T
  rw [c624_H_head c b q n, c624_H_succ c (b*q) q n,
    show b*q^2=(b*q)*q by ring, c624_H_scale c (b*q) q n,
    c624_tri_succ n, pow_add q (c624Tri n) (n+1), pow_succ (-1:ℂ) n, c624_D_succ q n]
  field_simp [c624_D_ne q hq n, c624_factor_ne q hq n] <;>
    simp only [pow_succ q n] <;> ring

private lemma c624_T_even (c b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c624T c b q (n+1)-c624T (c*q) (b*q) q (n+1) =
      (b-c)*q*c624T (c*q) (b*q^2) q n := by
  unfold c624T
  rw [c624_H_scale c b q (n+1), c624_H_head c b q n,
    show b*q^2=(b*q)*q by ring, c624_H_scale c (b*q) q n,
    c624_tri_succ n, pow_add q (c624Tri n) (n+1), pow_succ (-1:ℂ) n, c624_D_succ q n]
  field_simp [c624_D_ne q hq n, c624_factor_ne q hq n] <;>
    simp only [pow_succ q n] <;> ring

private lemma c624_R_odd (c b q : ℂ) (hq : ‖q‖ < 1) :
    c624R c b q = c624R c (b*q) q + b*q*c624R (c*q) (b*q^2) q := by
  have h1 := c624_summable c b q hq
  have h2 := c624_summable c (b*q) q hq
  have hd : c624R c b q-c624R c (b*q) q =
      b*q*c624R (c*q) (b*q^2) q := by
    calc
      _ = ∑' n : ℕ, (c624T c b q n-c624T c (b*q) q n) :=
        (h1.tsum_sub h2).symm
      _ = ∑' n : ℕ, (c624T c b q (n+1)-c624T c (b*q) q (n+1)) := by
        have h := (h1.sub h2).tsum_eq_zero_add
        simpa only [c624_T_zero,sub_self,zero_add] using h
      _ = ∑' n : ℕ, b*q*c624T (c*q) (b*q^2) q n :=
        tsum_congr (c624_T_odd c b q hq)
      _ = _ := by rw [c624R,tsum_mul_left]
  linear_combination hd

private lemma c624_R_even (c b q : ℂ) (hq : ‖q‖ < 1) :
    c624R c b q = c624R (c*q) (b*q) q +
      (b-c)*q*c624R (c*q) (b*q^2) q := by
  have h1 := c624_summable c b q hq
  have h2 := c624_summable (c*q) (b*q) q hq
  have hd : c624R c b q-c624R (c*q) (b*q) q =
      (b-c)*q*c624R (c*q) (b*q^2) q := by
    calc
      _ = ∑' n : ℕ, (c624T c b q n-c624T (c*q) (b*q) q n) :=
        (h1.tsum_sub h2).symm
      _ = ∑' n : ℕ, (c624T c b q (n+1)-c624T (c*q) (b*q) q (n+1)) := by
        have h := (h1.sub h2).tsum_eq_zero_add
        simpa only [c624_T_zero,sub_self,zero_add] using h
      _ = ∑' n : ℕ, (b-c)*q*c624T (c*q) (b*q^2) q n :=
        tsum_congr (c624_T_even c b q hq)
      _ = _ := by rw [c624R,tsum_mul_left]
  linear_combination hd

private def c624F (q : ℂ) (n : ℕ) : ℂ :=
  c624R (q^(n/2)) (q^n) q

private abbrev c624U (q : ℂ) : ℕ → ℂ :=
  ch6MainNum 0 (-1) 1 q

private lemma c624_F_step (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c624F q n = c624F q (n+1) + c624U q (n+1)*c624F q (n+2) := by
  have h2 : (n+2)/2=n/2+1 := by omega
  have hp1 : q^(n+1)=q^n*q := pow_succ q n
  have hp2 : q^(n+2)=q^n*q^2 := pow_add q n 2
  by_cases h : n%2=0
  · have ho : (n+1)%2=1 := by omega
    have h1 : (n+1)/2=n/2 := by omega
    change c624R (q^(n/2)) (q^n) q =
      c624R (q^((n+1)/2)) (q^(n+1)) q +
        ch6MainNum 0 (-1) 1 q (n+1)*c624R (q^((n+2)/2)) (q^(n+2)) q
    simp only [ch6MainNum,if_pos ho,zero_mul,zero_add,one_mul,h1,h2,
      pow_succ q (n/2),hp1,hp2]
    exact c624_R_odd (q^(n/2)) (q^n) q hq
  · have he : (n+1)%2≠1 := by omega
    have h1 : (n+1)/2=n/2+1 := by omega
    change c624R (q^(n/2)) (q^n) q =
      c624R (q^((n+1)/2)) (q^(n+1)) q +
        ch6MainNum 0 (-1) 1 q (n+1)*c624R (q^((n+2)/2)) (q^(n+2)) q
    simp only [ch6MainNum,if_neg he,one_mul,h1,h2,pow_succ q (n/2),hp1,hp2]
    have hcoef : (-1:ℂ)*(q^(n/2)*q)+q^n*q = (q^n-q^(n/2))*q := by ring
    rw [hcoef]
    exact c624_R_even (q^(n/2)) (q^n) q hq

-- The shifted parameters tend to zero. A single summable majorant works
-- simultaneously for every tail and every coefficient.
private lemma c624_F_limit (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c624F q) atTop (nhds 1) := by
  have hhalf : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨2*k, ?_⟩
    intro n hn
    omega
  have hp : Tendsto (fun n : ℕ => q^n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hh : Tendsto (fun n : ℕ => q^(n/2)) atTop (nhds 0) := hp.comp hhalf
  have hH (j : ℕ) :
      Tendsto (fun n : ℕ => c624H (q^(n/2)) (q^n) q j)
        atTop (nhds (if j=0 then 1 else 0)) := by
    induction j with
    | zero => simpa only [c624_H_zero,if_pos rfl,if_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (nhds 1))
    | succ j ih =>
      have h := hh.sub (hp.mul_const (q^j))
      have h' : Tendsto (fun n : ℕ => q^(n/2)-q^n*q^j) atTop (nhds 0) := by
        simpa only [zero_mul,sub_zero] using h
      simpa only [c624_H_succ,Nat.succ_ne_zero,if_false,mul_zero] using ih.mul h'
  have hpt (j : ℕ) :
      Tendsto (fun n : ℕ => c624T (q^(n/2)) (q^n) q j)
        atTop (nhds (if j=0 then 1 else 0)) := by
    cases j with
    | zero => simpa only [c624_T_zero,if_pos rfl,if_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (nhds 1))
    | succ j =>
      have h := (((hH (j+1)).const_mul ((-1:ℂ)^(j+1))).mul_const
        (q^(c624Tri (j+1)))).mul_const ((c624D q (j+1))⁻¹)
      simpa [c624T,div_eq_mul_inv] using h
  obtain ⟨C,hC⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq
    (eulerPochhammerInfinity_ne_zero q hq)
  have hm : Summable (fun j : ℕ => C*((2:ℝ)^j*‖q^(c624Tri j)‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular 2 q (by norm_num) hq).mul_left C
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      ‖c624T (q^(n/2)) (q^n) q j‖ ≤ C*((2:ℝ)^j*‖q^(c624Tri j)‖) := by
    refine Eventually.of_forall fun n j => ?_
    apply c624_T_bound _ _ q hq C 2 hC _ j
    rw [norm_pow,norm_pow]
    have h1 : ‖q‖^(n/2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have h2 : ‖q‖^n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    linarith
  have ht := tendsto_tsum_of_dominated_convergence hm hpt hdom
  have hs : (∑' j : ℕ, if j=0 then (1:ℂ) else 0)=1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [hj]
  change Tendsto (fun n : ℕ => ∑' j : ℕ, c624T (q^(n/2)) (q^n) q j)
    atTop (nhds 1)
  rw [hs] at ht
  exact ht

private lemma c624_T_one (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c624T 1 q q n = (-1:ℂ)^n*q^(n*(n+1)/2) := by
  have hH : c624H 1 q q n = c624D q n := by
    change Entry_1_6_1.affinePochhammer 1 q q n = Upstream.finiteQPoch q q n
    rw [Entry_1_6_1.affinePochhammer,finiteQPoch_eq_prod_range]
  rw [c624T,hH]
  change (-1:ℂ)^n*c624D q n*q^(n*(n+1)/2)/c624D q n = _
  calc
    _ = ((-1:ℂ)^n*q^(n*(n+1)/2))*(c624D q n / c624D q n) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [div_self (c624_D_ne q hq n), mul_one]

private lemma c624_F_zero (q : ℂ) : c624F q 0=1 := by
  have h : c624F q 0 = c624R 1 1 q := by simp [c624F]
  rw [h]
  unfold c624R
  rw [tsum_eq_single 0]
  · exact c624_T_zero 1 1 q
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [c624T,c624_H_head]

private lemma c624_F_one (q : ℂ) (hq : ‖q‖ < 1) :
    c624F q 1 = ∑' n : ℕ, (-1:ℂ)^n*q^(n*(n+1)/2) := by
  have h : c624F q 1 = c624R 1 q q := by norm_num [c624F]
  rw [h,c624R]
  exact tsum_congr (c624_T_one q hq)

private lemma c624_U_odd (q : ℂ) (k : ℕ) :
    c624U q (2*k+1)=q^(2*k+1) := by
  simp [c624U,ch6MainNum,show (2*k+1)%2=1 by omega]

private lemma c624_U_even (q : ℂ) (k : ℕ) :
    c624U q (2*k+2)=q^(2*k+2)-q^(k+1) := by
  simp only [c624U,ch6MainNum,show (2*k+2)%2=0 by omega,
    show (2*k+2)/2=k+1 by omega, Nat.zero_ne_one,if_false,one_mul]
  ring

private lemma c624_U_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖c624U q (n+1)‖) := by
  have hg := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2
  apply Summable.even_add_odd
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
    intro k
    change ‖c624U q (2*k+1)‖ ≤ 2*‖q‖^k
    rw [c624_U_odd,norm_pow]
    have h := pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (show k≤2*k+1 by omega)
    linarith [pow_nonneg (norm_nonneg q) k]
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
    intro k
    change ‖c624U q (2*k+2)‖ ≤ 2*‖q‖^k
    rw [c624_U_even]
    calc
      _ ≤ ‖q^(2*k+2)‖+‖q^(k+1)‖ := norm_sub_le _ _
      _ = ‖q‖^(2*k+2)+‖q‖^(k+1) := by rw [norm_pow,norm_pow]
      _ ≤ ‖q‖^k+‖q‖^k := add_le_add
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
      _ = _ := by ring

private abbrev c624C (u : ℕ → ℂ) (n : ℕ) :=
  ch6Continuants u (fun _ => 1) n

-- Uniform boundedness of the four coordinates uses only absolute
-- summability of the partial numerators, not any nonvanishing assumption.
private lemma c624_bound (u : ℕ → ℂ)
    (hs : Summable (fun n : ℕ => ‖u (n+1)‖)) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖(c624C u n).1.1‖ ≤ C ∧ ‖(c624C u n).1.2‖ ≤ C ∧
      ‖(c624C u n).2.1‖ ≤ C ∧ ‖(c624C u n).2.2‖ ≤ C := by
  let D : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, (1+‖u (k+1)‖)
  have hp : Multipliable (fun k : ℕ => (1:ℝ)+‖u (k+1)‖) :=
    Real.multipliable_one_add_of_summable hs
  have ht : Tendsto D atTop (nhds (∏' k : ℕ, (1+‖u (k+1)‖))) :=
    hp.tendsto_prod_tprod_nat
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  have hDle (n : ℕ) : D n≤C :=
    (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hC (D n) ⟨n,rfl⟩)
  have hpos (n : ℕ) : 0≤D n := by
    unfold D
    exact Finset.prod_nonneg fun _ _ => by positivity
  have hDsucc (n : ℕ) : D (n+1)=D n*(1+‖u (n+1)‖) := by
    simp only [D,Finset.prod_range_succ]
  have hmono (n : ℕ) : D n≤D (n+1) := by
    rw [hDsucc]
    nlinarith [mul_nonneg (hpos n) (norm_nonneg (u (n+1)))]
  have hstep (n : ℕ) (x y : ℂ) (hx : ‖x‖≤D n) (hy : ‖y‖≤D n) :
      ‖y+u (n+1)*x‖≤D (n+1) := by
    calc
      _ ≤ ‖y‖+‖u (n+1)*x‖ := norm_add_le _ _
      _ ≤ D n+‖u (n+1)‖*D n := by
        rw [norm_mul]
        exact add_le_add hy (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      _ = _ := by rw [hDsucc]; ring
  have hf (n : ℕ) :
      ‖(c624C u n).1.1‖ ≤ D n ∧ ‖(c624C u n).1.2‖ ≤ D n ∧
      ‖(c624C u n).2.1‖ ≤ D n ∧ ‖(c624C u n).2.2‖ ≤ D n := by
    induction n with
    | zero => simp [c624C,ch6Continuants,D]
    | succ n ih =>
      obtain ⟨h1,h2,h3,h4⟩ := ih
      change ‖(c624C u n).1.2‖ ≤ D (n+1) ∧
        ‖1*(c624C u n).1.2+u (n+1)*(c624C u n).1.1‖ ≤ D (n+1) ∧
        ‖(c624C u n).2.2‖ ≤ D (n+1) ∧
        ‖1*(c624C u n).2.2+u (n+1)*(c624C u n).2.1‖ ≤ D (n+1)
      simp only [one_mul]
      exact ⟨h2.trans (hmono n), hstep n _ _ h1 h2,
        h4.trans (hmono n), hstep n _ _ h3 h4⟩
  refine ⟨C,fun n => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hf n
  exact ⟨h1.trans (hDle n),h2.trans (hDle n),
    h3.trans (hDle n),h4.trans (hDle n)⟩

-- Exact finite invariant for a solution of the tail recurrence.
private lemma c624_invariant (u F : ℕ → ℂ)
    (hF : ∀ n : ℕ, F n=F (n+1)+u (n+1)*F (n+2)) (n : ℕ) :
    (c624C u n).1.2*F (n+1)+(c624C u n).1.1*(u (n+1)*F (n+2))=F 0 ∧
    (c624C u n).2.2*F (n+1)+(c624C u n).2.1*(u (n+1)*F (n+2))=F 1 := by
  induction n with
  | zero =>
    constructor
    · simpa [c624C,ch6Continuants] using (hF 0).symm
    · simp [c624C,ch6Continuants]
  | succ n ih =>
    change ((1*(c624C u n).1.2+u (n+1)*(c624C u n).1.1)*F (n+2)+
        (c624C u n).1.2*(u (n+2)*F (n+3))=F 0) ∧
      ((1*(c624C u n).2.2+u (n+1)*(c624C u n).2.1)*F (n+2)+
        (c624C u n).2.2*(u (n+2)*F (n+3))=F 1)
    have h := hF (n+1)
    change F (n+1)=F (n+2)+u (n+2)*F (n+3) at h
    constructor
    · linear_combination ih.1 - (c624C u n).1.2*h
    · linear_combination ih.2 - (c624C u n).2.2*h

private lemma c624_mul_zero (X Y : ℕ → ℂ) (C : ℝ)
    (hX : ∀ n, ‖X n‖≤C) (hY : Tendsto Y atTop (nhds 0)) :
    Tendsto (fun n => X n*Y n) atTop (nhds 0) := by
  apply squeeze_zero_norm (a := fun n => C*‖Y n‖)
  · intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hX n) (norm_nonneg _)
  · simpa using (tendsto_norm.comp hY).const_mul C

private lemma c624_column_limit (u F X Y : ℕ → ℂ) (v : ℂ) (C : ℝ)
    (hu : Summable (fun n : ℕ => ‖u (n+1)‖))
    (hF : Tendsto F atTop (nhds 1))
    (hX : ∀ n, ‖X n‖≤C) (hY : ∀ n, ‖Y n‖≤C)
    (hinv : ∀ n, X n*F (n+1)+Y n*(u (n+1)*F (n+2))=v) :
    Tendsto X atTop (nhds v) := by
  have hF1 : Tendsto (fun n : ℕ => F (n+1)) atTop (nhds 1) :=
    hF.comp (tendsto_add_atTop_nat 1)
  have hF2 : Tendsto (fun n : ℕ => F (n+2)) atTop (nhds 1) :=
    hF.comp (tendsto_add_atTop_nat 2)
  have hu0 : Tendsto (fun n : ℕ => u (n+1)) atTop (nhds 0) :=
    squeeze_zero_norm (fun _ => le_rfl) hu.tendsto_atTop_zero
  have hdiff : Tendsto (fun n : ℕ => (1:ℂ)-F (n+1)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1:ℂ)) atTop (nhds 1)).sub hF1
  have hprod : Tendsto (fun n : ℕ => u (n+1)*F (n+2)) atTop (nhds 0) := by
    simpa using hu0.mul hF2
  have h1 := c624_mul_zero X (fun n => 1-F (n+1)) C hX hdiff
  have h2 := c624_mul_zero Y (fun n => u (n+1)*F (n+2)) C hY hprod
  have hz : Tendsto (fun n => X n-v) atTop (nhds 0) := by
    apply (show Tendsto (fun n => X n*(1-F (n+1))-Y n*(u (n+1)*F (n+2)))
        atTop (nhds 0) by simpa using h1.sub h2).congr'
    exact Eventually.of_forall fun n => by
      rw [← hinv n]
      ring
  simpa only [sub_add_cancel,zero_add] using hz.add_const v

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) ∧
    ch6HasCF true 1 (ch6MainNum 0 (-1) 1 q) (fun _ => 1)
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) := by
  have hs : Summable (fun n : ℕ => (-1:ℂ)^n*q^(n*(n+1)/2)) := by
    exact (c624_summable 1 q q hq).congr (c624_T_one q hq)
  refine ⟨hs,?_⟩
  let u := c624U q
  let F := c624F q
  have hu : Summable (fun n : ℕ => ‖u (n+1)‖) := c624_U_summable q hq
  have hF : Tendsto F atTop (nhds 1) := c624_F_limit q hq
  have hrec : ∀ n : ℕ, F n=F (n+1)+u (n+1)*F (n+2) := c624_F_step q hq
  obtain ⟨C,hC⟩ := c624_bound u hu
  have hA := c624_column_limit u F
    (fun n => (c624C u n).1.2) (fun n => (c624C u n).1.1) (F 0) C
    hu hF (fun n => (hC n).2.1) (fun n => (hC n).1)
    (fun n => (c624_invariant u F hrec n).1)
  have hB := c624_column_limit u F
    (fun n => (c624C u n).2.2) (fun n => (c624C u n).2.1) (F 1) C
    hu hF (fun n => (hC n).2.2.2) (fun n => (hC n).2.2.1)
    (fun n => (c624_invariant u F hrec n).2)
  have hF0 : F 0=1 := c624_F_zero q
  have hF1 : F 1=∑' n : ℕ, (-1:ℂ)^n*q^(n*(n+1)/2) := c624_F_one q hq
  rw [hF0] at hA
  rw [hF1] at hB
  unfold ch6HasCF
  simp only [if_true,one_mul]
  constructor
  · exact hA.eventually (eventually_ne_nhds one_ne_zero)
  · have hd := hB.div hA (one_ne_zero : (1:ℂ) ≠ 0)
    change Tendsto (fun n : ℕ => (c624C u n).2.2 / (c624C u n).1.2)
      atTop (nhds ((∑' n : ℕ, (-1:ℂ)^n*q^(n*(n+1)/2)) / 1)) at hd
    rw [div_one] at hd
    change Tendsto (fun n : ℕ => (c624C u n).2.2 / (c624C u n).1.2)
      atTop _
    exact hd
