-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:51:42.454273+00:00
-- url     : https://prove2.me/submissions/8f76cc1c-5103-4af1-bbf1-0d7850d6afb5

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_99.hex_ba.Def_RNotes_PartII_Chapter06_Entry_6_3_9_Proof
import Definitions.hex_1c.hex_88.Def_RNotes_PartII_Chapter01_RogersFine
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_9`

Title: Special continued fraction 9.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.9, p. 155, eq. (6.2.39).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

private abbrev c629P := RNotes.qPochhammerInfinity
private abbrev c629D (q : ℂ) (k : ℕ) : ℂ := Upstream.finiteQPoch q q k
private abbrev c629O (q : ℂ) (k : ℕ) : ℂ := Upstream.finiteQPoch q (q^2) k

private theorem c629_disk (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k≠0) :
    ‖q^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

private theorem c629_arg_disk (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖q*(q^2)^k‖ < 1 := by
  rw [← pow_mul q 2 k,← pow_succ' q (2*k)]
  exact c629_disk q hq (2*k+1) (by omega)

private def c629c (q : ℂ) (k : ℕ) : ℂ := c629O q k / c629D q k

private theorem c629c_zero (q : ℂ) : c629c q 0 = 1 := by
  simp [c629c,c629O,c629D,Upstream.finiteQPoch_zero]

private theorem c629c_lim (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c629c q) atTop (𝓝 (c629P q (q^2) / c629P q q)) :=
  (tendsto_finiteQPoch_atTop q (q^2) (c629_disk q hq 2 (by decide))).div
    (tendsto_finiteQPoch_atTop q q hq) (eulerPochhammerInfinity_ne_zero q hq)

private theorem c629c_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ k, ‖c629c q k‖≤C := by
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto
    (c629c q) (c629c_lim q hq)).exists_norm_le
  exact ⟨C,(norm_nonneg _).trans (hC _ ⟨0,rfl⟩),fun k => hC _ ⟨k,rfl⟩⟩

private theorem c629_factor_ne (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    1-q^(k+1) ≠ 0 := by
  have h := eulerPochhammerFactor_ne_zero q hq k
  rw [qPochhammerFactor,← pow_succ' q k] at h
  exact h

private theorem c629c_step (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (1-q^(k+1))*c629c q (k+1) = (1-q^(2*k+1))*c629c q k := by
  have hd : c629D q k ≠ 0 := finiteEulerPochhammer_ne_zero q hq k
  have hf := c629_factor_ne q hq k
  have he : q*(q^2)^k=q^(2*k+1) := by
    rw [← pow_mul q 2 k,pow_succ' q (2*k)]
  have hD : c629D q (k+1) = c629D q k*(1-q^(k+1)) := by
    change Upstream.finiteQPoch q q (k+1) = _
    rw [Upstream.finiteQPoch_succ,← pow_succ' q k]
  have hO : c629O q (k+1) = c629O q k*(1-q^(2*k+1)) := by
    change Upstream.finiteQPoch q (q^2) (k+1) = _
    rw [Upstream.finiteQPoch_succ,he]
  unfold c629c
  rw [hD,hO]
  have halg (A B X Y : ℂ) (hB : B≠0) (hX : X≠0) :
      X*(A*Y/(B*X)) = Y*(A/B) := by field_simp [hB,hX] <;> ring
  exact halg _ _ _ _ hd hf

private def c629FTerm (q t : ℂ) (k : ℕ) : ℂ := c629c q k*t^k
private def c629F (q t : ℂ) : ℂ := ∑' k : ℕ, c629FTerm q t k

private theorem c629F_summable (q t : ℂ) (hq : ‖q‖<1) (ht : ‖t‖<1) :
    Summable (c629FTerm q t) := by
  obtain ⟨C,hC0,hC⟩ := c629c_bound q hq
  apply ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left C).of_norm_bounded
  intro k
  rw [c629FTerm,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (hC k) (by positivity)

private theorem c629F_term_step (q t : ℂ) (hq : ‖q‖<1) (k : ℕ) :
    c629FTerm q t (k+1) - c629FTerm q (q*t) (k+1) =
      t*c629FTerm q t k - q*t*c629FTerm q (q^2*t) k := by
  have h := c629c_step q hq k
  have he : q^(2*k+1)=q*(q^2)^k := by
    rw [pow_succ' q (2*k),pow_mul q 2 k]
  rw [he] at h
  unfold c629FTerm
  rw [mul_pow q t (k+1),mul_pow (q^2) t k,pow_succ t k]
  linear_combination (t^k*t)*h

private theorem c629F_step (q t : ℂ) (hq : ‖q‖<1) (ht : ‖t‖<1) :
    (1-t)*c629F q t = c629F q (q*t) - q*t*c629F q (q^2*t) := by
  have hqt : ‖q*t‖<1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg q) hq ht.le
  have hq2 := c629_disk q hq 2 (by decide)
  have hQt : ‖q^2*t‖<1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg (q^2)) hq2 ht.le
  have hs := c629F_summable q t hq ht
  have hs' := c629F_summable q (q*t) hq hqt
  have hs'' := c629F_summable q (q^2*t) hq hQt
  have hd : c629F q t - c629F q (q*t) =
      t*c629F q t - q*t*c629F q (q^2*t) := by
    unfold c629F
    rw [← hs.tsum_sub hs', (hs.sub hs').tsum_eq_zero_add]
    have hz : c629FTerm q t 0-c629FTerm q (q*t) 0=0 := by simp [c629FTerm]
    rw [hz,zero_add,← tsum_mul_left,← tsum_mul_left,
      ← (hs.mul_left t).tsum_sub (hs''.mul_left (q*t))]
    exact tsum_congr (c629F_term_step q t hq)
  linear_combination hd

-- The boundary value at t=1 is obtained from a finite telescope.
-- No divergent series at t=1 is ever evaluated.
private theorem c629_partial (q : ℂ) (hq : ‖q‖<1) (N : ℕ) :
    c629c q N =
      (∑ k ∈ Finset.range (N+1), c629FTerm q q k) -
      q*(∑ k ∈ Finset.range N, c629FTerm q (q^2) k) := by
  induction N with
  | zero => simp [c629FTerm,c629c_zero]
  | succ n ih =>
    have h := c629c_step q hq n
    rw [show q^(2*n+1)=q*(q^2)^n by rw [pow_succ' q (2*n),pow_mul q 2 n]] at h
    rw [Finset.sum_range_succ (c629FTerm q q) (n+1),
      Finset.sum_range_succ (c629FTerm q (q^2)) n]
    simp only [c629FTerm]
    simp only [c629FTerm] at ih
    linear_combination ih+h

private theorem c629_boundary (q : ℂ) (hq : ‖q‖<1) :
    c629P q (q^2)/c629P q q = c629F q q - q*c629F q (q^2) := by
  have hq2 := c629_disk q hq 2 (by decide)
  have ha : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1), c629FTerm q q k)
      atTop (𝓝 (c629F q q)) :=
    ((c629F_summable q q hq hq).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hb : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, c629FTerm q (q^2) k)
      atTop (𝓝 (c629F q (q^2))) :=
    (c629F_summable q (q^2) hq hq2).hasSum.tendsto_sum_nat
  have ht : Tendsto (c629c q) atTop (𝓝 (c629F q q-q*c629F q (q^2))) := by
    apply (ha.sub (hb.const_mul q)).congr
    intro n
    exact (c629_partial q hq n).symm
  exact tendsto_nhds_unique (c629c_lim q hq) ht

private def c629u (q : ℂ) (n : ℕ) : ℂ := q^(2*n)-q^n

private def c629T (q : ℂ) : ℕ → ℂ
  | 0 => c629P q (q^2)
  | n+1 => c629P (q^(n+1)) q*c629F q (q^(n+1))

private theorem c629P_step (q : ℂ) (hq : ‖q‖<1) (n : ℕ) :
    c629P (q^n) q = (1-q^n)*c629P (q^(n+1)) q := by
  have h := qPochhammerInfinity_one_step (q^n) q hq
  rw [← pow_succ q n] at h
  exact h

private theorem c629T_rec (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c629T q n = c629T q (n+1) + c629u q (n+1)*c629T q (n+2) := by
  cases n with
  | zero =>
    have h := (div_eq_iff (eulerPochhammerInfinity_ne_zero q hq)).mp
      (c629_boundary q hq)
    have hp := c629P_step q hq 1
    simp only [pow_one] at hp
    simp only [Nat.zero_add,c629T,c629u,Nat.mul_one,pow_one]
    change c629P q (q^2) =
      c629P q q*c629F q q+(q^2-q)*(c629P (q^2) q*c629F q (q^2))
    calc
      _ = (c629F q q-q*c629F q (q^2))*c629P q q := h
      _ = _ := by
        have hmul : c629P q q = (1-q)*c629P (q^2) q := hp
        rw [hmul]
        ring
  | succ n =>
    have hd := c629_disk q hq (n+1) (by omega)
    have hF := c629F_step q (q^(n+1)) hq hd
    rw [← pow_succ' q (n+1),
      show q^2*q^(n+1)=q^(n+1+2) by rw [← pow_add]; congr 1 <;> omega] at hF
    have hp1 := c629P_step q hq (n+1)
    have hp2 := c629P_step q hq (n+1+1)
    have hu : q^(2*(n+1+1))-q^(n+1+1) =
        -(q^(n+1+1))*(1-q^(n+1+1)) := by
      rw [show 2*(n+1+1)=(n+1+1)+(n+1+1) by omega,pow_add]
      ring
    change c629P (q^(n+1)) q*c629F q (q^(n+1)) =
      c629P (q^(n+1+1)) q*c629F q (q^(n+1+1)) +
      (q^(2*(n+1+1))-q^(n+1+1))*
        (c629P (q^(n+1+2)) q*c629F q (q^(n+1+2)))
    rw [hu,hp1]
    have hp2' : c629P (q^(n+1+1)) q =
        (1-q^(n+1+1))*c629P (q^(n+1+2)) q := hp2
    calc
      _ = c629P (q^(n+1+1)) q *
          ((1-q^(n+1))*c629F q (q^(n+1))) := by ring
      _ = c629P (q^(n+1+1)) q *
          (c629F q (q^(n+1+1))-q^(n+1+1)*c629F q (q^(n+1+2))) := by
            rw [hF]
      _ = _ := by
        rw [hp2']
        ring

private theorem c629F_lim (q : ℂ) (hq : ‖q‖<1) :
    Tendsto (fun n : ℕ => c629F q (q^n)) atTop (𝓝 1) := by
  obtain ⟨C,hC0,hC⟩ := c629c_bound q hq
  let g : ℕ → ℂ := fun k => if k=0 then 1 else 0
  have hg : HasSum g 1 := hasSum_ite_eq (0:ℕ) (1:ℂ)
  have hpt (k : ℕ) :
      Tendsto (fun n : ℕ => c629FTerm q (q^n) k) atTop (𝓝 (g k)) := by
    by_cases hk : k=0
    · subst k
      simp [c629FTerm,c629c_zero,g]
    · have hi : Tendsto (fun n : ℕ => n*k) atTop atTop := by
        refine tendsto_atTop_atTop.2 (fun B => ⟨B,fun n hn => ?_⟩)
        have hh := Nat.mul_le_mul_left n (show 1≤k by omega)
        rw [mul_one] at hh
        exact hn.trans hh
      have h := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hi).const_mul (c629c q k)
      simpa only [Function.comp_def,g,if_neg hk,c629FTerm,pow_mul,mul_zero] using h
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ‖c629FTerm q (q^n) k‖ ≤ C*‖q‖^k := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    intro k
    have he : k≤n*k := by
      simpa only [one_mul] using Nat.mul_le_mul_right k hn
    rw [c629FTerm,← pow_mul q n k,norm_mul,norm_pow]
    exact mul_le_mul (hC k) (pow_le_pow_of_le_one (norm_nonneg q) hq.le he)
      (by positivity) hC0
  have hh := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C) hpt hdom
  rw [hg.tsum_eq] at hh
  exact hh

private theorem c629T_lim (q : ℂ) (hq : ‖q‖<1) :
    Tendsto (c629T q) atTop (𝓝 1) := by
  have hp : Tendsto (fun n : ℕ => c629P (q^n) q) atTop (𝓝 1) := by
    simpa only [one_mul] using tendsto_qPochhammerInfinity_parameter_qpow (1:ℂ) q hq
  have ht := hp.mul (c629F_lim q hq)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  cases n with
  | zero => omega
  | succ n => rfl

private theorem c629u_summable (q : ℂ) (hq : ‖q‖<1) :
    Summable (fun n : ℕ => ‖c629u q (n+1)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  intro n
  have h1 : ‖q^(n+1)‖≤‖q‖^n := by
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have h2 : ‖q^(2*(n+1))‖≤‖q‖^n := by
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  unfold c629u
  calc
    _ ≤ ‖q^(2*(n+1))‖+‖q^(n+1)‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

private abbrev c629S (q : ℂ) (n : ℕ) :=
  ch6Continuants (c629u q) (fun _ => 1) n

private theorem c629S_step (q : ℂ) (n : ℕ) :
    c629S q (n+1) =
      (((c629S q n).1.2,
        (c629S q n).1.2+c629u q (n+1)*(c629S q n).1.1),
       ((c629S q n).2.2,
        (c629S q n).2.2+c629u q (n+1)*(c629S q n).2.1)) := by
  change ch6Continuants (c629u q) (fun _ => 1) (n+1) = _
  rw [ch6Continuants]
  simp only [one_mul]

private theorem c629_invariants (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((c629S q n).1.2*c629T q (n+1) +
      (c629S q n).1.1*(c629u q (n+1)*c629T q (n+2)) =
        c629T q 0) ∧
    ((c629S q n).2.2*c629T q (n+1) +
      (c629S q n).2.1*(c629u q (n+1)*c629T q (n+2)) =
        c629T q 1) := by
  induction n with
  | zero =>
    constructor
    · simpa [c629S,ch6Continuants] using (c629T_rec q hq 0).symm
    · simp [c629S,ch6Continuants]
  | succ n ih =>
    rw [c629S_step]
    simp only [Prod.fst,Prod.snd]
    constructor
    · calc
        _ = (c629S q n).1.2*c629T q (n+1) +
              (c629S q n).1.1*(c629u q (n+1)*c629T q (n+2)) := by
                rw [c629T_rec q hq (n+1)]
                ring
        _ = _ := ih.1
    · calc
        _ = (c629S q n).2.2*c629T q (n+1) +
              (c629S q n).2.1*(c629u q (n+1)*c629T q (n+2)) := by
                rw [c629T_rec q hq (n+1)]
                ring
        _ = _ := ih.2

private def c629M (q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1+‖c629u q (j+1)‖)

private theorem c629M_nonneg (q : ℂ) (n : ℕ) : 0≤c629M q n := by
  unfold c629M
  exact Finset.prod_nonneg fun j _ => by positivity

private theorem c629M_step (q : ℂ) (n : ℕ) :
    c629M q (n+1) = c629M q n*(1+‖c629u q (n+1)‖) := by
  simp only [c629M,Finset.prod_range_succ]

private theorem c629S_bound (q : ℂ) (n : ℕ) :
    ‖(c629S q n).1.1‖ ≤ c629M q n ∧
    ‖(c629S q n).1.2‖ ≤ c629M q n ∧
    ‖(c629S q n).2.1‖ ≤ c629M q n ∧
    ‖(c629S q n).2.2‖ ≤ c629M q n := by
  induction n with
  | zero => simp [c629S,ch6Continuants,c629M]
  | succ n ih =>
    have hm : c629M q n ≤ c629M q (n+1) := by
      rw [c629M_step]
      nlinarith [mul_nonneg (c629M_nonneg q n) (norm_nonneg (c629u q (n+1)))]
    have hadd (x y : ℂ) (hx : ‖x‖ ≤ c629M q n) (hy : ‖y‖ ≤ c629M q n) :
        ‖x+c629u q (n+1)*y‖ ≤ c629M q (n+1) := by
      calc
        _ ≤ ‖x‖+‖c629u q (n+1)‖*‖y‖ := by
          simpa only [norm_mul] using norm_add_le x (c629u q (n+1)*y)
        _ ≤ c629M q n+‖c629u q (n+1)‖*c629M q n :=
          add_le_add hx (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = _ := by rw [c629M_step]; ring
    rw [c629S_step]
    exact ⟨ih.2.1.trans hm,hadd _ _ ih.2.1 ih.1,ih.2.2.2.trans hm,
      hadd _ _ ih.2.2.2 ih.2.2.1⟩

private theorem c629M_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ n, c629M q n ≤ C := by
  have hs : Summable (fun n : ℕ => ‖(‖c629u q (n+1)‖ : ℝ)‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using c629u_summable q hq
  have hm : Tendsto (c629M q) atTop
      (𝓝 (∏' j : ℕ, (1+‖c629u q (j+1)‖))) :=
    (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto (c629M q) hm).exists_norm_le
  have hh (n : ℕ) : c629M q n ≤ C := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (c629M_nonneg q n)] using hC _ ⟨n,rfl⟩
  exact ⟨C,(c629M_nonneg q 0).trans (hh 0),hh⟩

private theorem c629_extract (q : ℂ) (hq : ‖q‖ < 1)
    (a p : ℕ → ℂ) (z : ℂ) (C : ℝ) (hC0 : 0≤C) (hC : ∀ n, ‖p n‖≤C)
    (hinv : ∀ n, a n*c629T q (n+1) +
      p n*(c629u q (n+1)*c629T q (n+2))=z) :
    Tendsto a atTop (𝓝 z) := by
  have ht := c629T_lim q hq
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto (c629T q) ht).exists_norm_le
  have hK0 : 0≤K := (norm_nonneg _).trans (hK _ ⟨0,rfl⟩)
  have hK' (n : ℕ) : ‖c629T q n‖≤K := hK _ ⟨n,rfl⟩
  have hu := (c629u_summable q hq).tendsto_atTop_zero
  have herr : Tendsto (fun n : ℕ => p n*(c629u q (n+1)*c629T q (n+2))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,norm_mul]
    have hbound : Tendsto (fun n : ℕ => (C*K)*‖c629u q (n+1)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hu.const_mul (C*K)
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hbound
    apply Filter.Eventually.of_forall
    intro n
    calc
      _ ≤ C*(‖c629u q (n+1)‖*K) :=
        mul_le_mul (hC n) (mul_le_mul_of_nonneg_left (hK' (n+2)) (norm_nonneg _))
          (by positivity) hC0
      _ = _ := by ring
  have hprod : Tendsto (fun n : ℕ => a n*c629T q (n+1)) atTop (𝓝 z) := by
    have h := (tendsto_const_nhds (x:=z)).sub herr
    rw [sub_zero] at h
    apply h.congr
    intro n
    change z - p n*(c629u q (n+1)*c629T q (n+2)) =
      a n*c629T q (n+1)
    linear_combination -(hinv n)
  have ht1 : Tendsto (fun n : ℕ => c629T q (n+1)) atTop (𝓝 1) :=
    ht.comp (tendsto_atTop_atTop.2 fun N => ⟨N,fun n hn => by omega⟩)
  have hd := hprod.div ht1 (one_ne_zero : (1:ℂ)≠0)
  rw [div_one] at hd
  refine Filter.Tendsto.congr' ?_ hd
  filter_upwards [ht1.eventually_ne (one_ne_zero : (1:ℂ)≠0)] with n hn
  change a n*c629T q (n+1)/c629T q (n+1)=a n
  field_simp [hn]

-- A double q-binomial expansion converts the mixed-base generating
-- function at t=q into the simpler one-denominator-free residual.
private def c629Z (Q t : ℂ) (k : ℕ) : ℂ := t^k/c629D Q k

private theorem c629Z_eq (Q t : ℂ) (k : ℕ) :
    c629Z Q t k = qBinomialTerm 0 Q t k := by
  simp only [c629Z,qBinomialTerm,qBinomialCoefficient,c629D,
    Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

private theorem c629Z_summable (Q t : ℂ) (hQ : ‖Q‖<1) (ht : ‖t‖<1) :
    Summable (c629Z Q t) :=
  (qBinomialSeries_summable 0 Q t hQ ht).congr (fun k => (c629Z_eq Q t k).symm)

private theorem c629Z_cross (Q t : ℂ) (hQ : ‖Q‖<1) (ht : ‖t‖<1) :
    c629P t Q*(∑' k : ℕ, c629Z Q t k)=1 := by
  have he : (∑' k : ℕ, c629Z Q t k)=qBinomialSeries 0 Q t :=
    tsum_congr (c629Z_eq Q t)
  rw [he]
  have h := qBinomialTheorem_crossMultiplied 0 Q t hQ ht
  simpa [qPochhammerInfinity,qPochhammerFactor] using h

private def c629K (q : ℂ) (n k : ℕ) : ℂ :=
  c629Z q q n*c629Z (q^2) q k*(q^2)^(n*k)

private theorem c629K_summable (q : ℂ) (hq : ‖q‖<1) :
    Summable (Function.uncurry (c629K q)) := by
  have hQ := c629_disk q hq 2 (by decide)
  have h1 := (c629Z_summable q q hq hq).norm
  have h2 := (c629Z_summable (q^2) q hQ hq).norm
  have hmajor : Summable (fun p : ℕ×ℕ => ‖c629Z q q p.1‖*‖c629Z (q^2) q p.2‖) :=
    h1.mul_of_nonneg h2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n,k⟩
  change ‖c629K q n k‖ ≤ ‖c629Z q q n‖*‖c629Z (q^2) q k‖
  rw [c629K,norm_mul,norm_mul,norm_pow]
  have hpow : ‖q^2‖^(n*k)≤1 := pow_le_one₀ (norm_nonneg _) hQ.le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (norm_nonneg (c629Z q q n)) (norm_nonneg (c629Z (q^2) q k)))

private theorem c629K_row (q : ℂ) (n : ℕ) :
    (∑' k : ℕ, c629K q n k) =
      c629Z q q n*(∑' k : ℕ, c629Z (q^2) (q*(q^2)^n) k) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  unfold c629K c629Z
  rw [mul_pow q ((q^2)^n) k,← pow_mul (q^2) n k]
  ring

private theorem c629K_col (q : ℂ) (k : ℕ) :
    (∑' n : ℕ, c629K q n k) =
      c629Z (q^2) q k*(∑' n : ℕ, c629Z q (q*(q^2)^k) n) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold c629K c629Z
  rw [mul_pow q ((q^2)^k) n,← pow_mul (q^2) k n,Nat.mul_comm k n]
  ring

private theorem c629_row_eval (q : ℂ) (hq : ‖q‖<1) (n : ℕ) :
    c629P q (q^2)*(∑' k : ℕ, c629K q n k)=c629FTerm q q n := by
  have hQ := c629_disk q hq 2 (by decide)
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q (q^2) hQ n
  have hs := c629Z_cross (q^2) (q*(q^2)^n) hQ (c629_arg_disk q hq n)
  calc
    _ = (c629O q n*c629Z q q n)*
          (c629P (q*(q^2)^n) (q^2)*(∑' k : ℕ, c629Z (q^2) (q*(q^2)^n) k)) := by
            rw [c629K_row]
            change RNotes.qPochhammerInfinity q (q^2)*_ = _
            rw [hsplit]
            ring
    _ = _ := by
      rw [hs,mul_one]
      unfold c629FTerm c629c c629Z
      ring

private theorem c629_col_eval (q : ℂ) (hq : ‖q‖<1) (k : ℕ) :
    c629P q q*(∑' n : ℕ, c629K q n k)=c629O q k*q^k := by
  have hQ := c629_disk q hq 2 (by decide)
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq (2*k)
  rw [pow_mul q 2 k] at hsplit
  have hprod := finiteQPoch_even_odd q q k
  rw [show q*q=q^2 by ring] at hprod
  have hc : c629D (q^2) k*c629Z (q^2) q k=q^k := by
    unfold c629Z
    have hd : c629D (q^2) k ≠ 0 := finiteEulerPochhammer_ne_zero (q^2) hQ k
    rw [mul_comm]
    exact (div_mul_cancel₀ _ hd)
  have hs := c629Z_cross q (q*(q^2)^k) hq (c629_arg_disk q hq k)
  calc
    _ = (c629O q k*(c629D (q^2) k*c629Z (q^2) q k))*
          (c629P (q*(q^2)^k) q*(∑' n : ℕ, c629Z q (q*(q^2)^k) n)) := by
            rw [c629K_col]
            change RNotes.qPochhammerInfinity q q*_ = _
            rw [hsplit,hprod]
            ring
    _ = _ := by rw [hs,hc,mul_one]

private theorem c629_initial (q : ℂ) (hq : ‖q‖<1) :
    c629T q 1 = c629T q 0*(∑' n : ℕ, c629O q n*q^n) := by
  have hK := c629K_summable q hq
  have hrow : c629P q (q^2)*(∑' n : ℕ, ∑' k : ℕ, c629K q n k)=c629F q q := by
    rw [← tsum_mul_left]
    exact tsum_congr (c629_row_eval q hq)
  have hcol : c629P q q*(∑' k : ℕ, ∑' n : ℕ, c629K q n k)=
      ∑' k : ℕ, c629O q k*q^k := by
    rw [← tsum_mul_left]
    exact tsum_congr (c629_col_eval q hq)
  rw [hK.tsum_comm] at hcol
  simp only [Nat.zero_add,c629T,pow_one]
  change c629P q q*c629F q q = c629P q (q^2)*(∑' n : ℕ, c629O q n*q^n)
  rw [← hrow,← hcol]
  ring

-- Specialize the homogeneous Rogers--Fine theorem at a=t=q, b=0,
-- base q². This does not require an auxiliary parameter of norm <1.
private def c629Theta (q : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n*q^(3*n^2+2*n)*(1+q^(2*n+1))

private theorem c629_RF_right (q : ℂ) (hq : ‖q‖<1) (n : ℕ) :
    RogersFine.rightTerm q 0 (q^2) q n = (1-q)*c629Theta q n := by
  let b : ℕ := Entry_1_6_1.backwardTriangular n
  have hback : b+n=RNotesQseries.triangular n :=
    Entry_1_6_1.backwardTriangular_add n
  have htri := RNotesQseries.two_mul_triangular n
  have hprod : n*(n-1)+n=n^2 := by
    cases n with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one]; ring
  have hexp : 4*n+2*b+n+2*(n*(n-1))=3*n^2+2*n := by
    nlinarith only [hback,htri,hprod]
  have hhom : RogersFine.homogeneousPochhammer q 0 (q^2) q n =
      (-1:ℂ)^n*q^(4*n+2*b) := by
    rw [RogersFine.homogeneousPochhammer,Entry_1_6_1.affinePochhammer_zero,
      show q*q*q^2=q^4 by ring]
    change (-1:ℂ)^n*(q^4)^n*(q^2)^b = _
    rw [← pow_mul q 4 n,← pow_mul q 2 b]
    calc
      _ = (-1:ℂ)^n*(q^(4*n)*q^(2*b)) := by ring
      _ = _ := by rw [← pow_add]
  have hQ := c629_disk q hq 2 (by decide)
  have hden : Upstream.finiteQPoch (q*(q^2)) (q^2) n ≠ 0 := by
    simpa only [pow_one] using
      (finiteQPoch_ne_zero_of_norm_lt_one _ _ (c629_arg_disk q hq 1) hQ n)
  have hshift := finiteQPoch_parameter_shift q (q^2) n
  have hlin : 1-q*q*(q^2)^(2*n) =
      (1-q*(q^2)^n)*(1+q*(q^2)^n) := by
    rw [show 2*n=n+n by omega,pow_add]
    ring
  have hpower : (-1:ℂ)^n*q^(4*n+2*b)*q^n*(q^2)^(n*(n-1)) =
      (-1:ℂ)^n*q^(3*n^2+2*n) := by
    rw [← pow_mul q 2 (n*(n-1))]
    calc
      _ = (-1:ℂ)^n*((q^(4*n+2*b)*q^n)*q^(2*(n*(n-1)))) := by ring
      _ = _ := by rw [← pow_add q (4*n+2*b) n,← pow_add,hexp]
  have harg : q*(q^2)^n=q^(2*n+1) := by
    rw [← pow_mul q 2 n,pow_succ' q (2*n)]
  rw [RogersFine.rightTerm,RogersFine.coreTerm,RogersFine.coreNumerator,
    RogersFine.coreDenominator,hhom,Entry_1_3_2.finiteQPoch_zero_parameter,
    one_mul,hlin]
  calc
    _ = (((-1:ℂ)^n*q^(4*n+2*b)*q^n*(q^2)^(n*(n-1)))*
        (1+q*(q^2)^n)*((1-q*(q^2)^n)*c629O q n)) /
          Upstream.finiteQPoch (q*(q^2)) (q^2) n := by ring
    _ = (((-1:ℂ)^n*q^(4*n+2*b)*q^n*(q^2)^(n*(n-1)))*
        (1+q*(q^2)^n)*(1-q)*Upstream.finiteQPoch (q*(q^2)) (q^2) n) /
          Upstream.finiteQPoch (q*(q^2)) (q^2) n := by
            change _ = _
            rw [show c629O q n=Upstream.finiteQPoch q (q^2) n from rfl,← hshift]
            ring
    _ = _ := by
      rw [mul_div_cancel_right₀ _ hden,hpower,harg,c629Theta]
      ring

private theorem c629_residual (q : ℂ) (hq : ‖q‖<1) :
    (∑' n : ℕ, c629O q n*q^n) = ∑' n : ℕ, c629Theta q n := by
  have hQ := c629_disk q hq 2 (by decide)
  have hden : RogersFine.DenominatorAdmissible 0 (q^2) := by
    intro n
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  have h := RogersFine.identity q 0 (q^2) q ⟨hQ,hq⟩ hden
  change (1-q)*RogersFine.leftSeries q 0 (q^2) q =
    RogersFine.rightSeries q 0 (q^2) q at h
  have hl : RogersFine.leftSeries q 0 (q^2) q =
      ∑' n : ℕ, c629O q n*q^n := by
    unfold RogersFine.leftSeries
    apply tsum_congr
    intro n
    simp [RogersFine.leftTerm,c629O,Entry_1_3_2.finiteQPoch_zero_parameter]
  have hr : RogersFine.rightSeries q 0 (q^2) q =
      (1-q)*(∑' n : ℕ, c629Theta q n) := by
    unfold RogersFine.rightSeries
    rw [← tsum_mul_left]
    exact tsum_congr (c629_RF_right q hq)
  rw [hl,hr] at h
  apply mul_left_cancel₀ (show 1-q≠0 by
    simpa only [Nat.zero_add,pow_one] using c629_factor_ne q hq 0)
  exact h

private theorem c629_theta_summable (q : ℂ) (hq : ‖q‖<1) :
    Summable (c629Theta q) := by
  have h := RNotes.PartII.Chapter06.Entry_6_3_9_Proof.cubicTerm_summable (-1) q hq
  apply h.congr
  intro n
  unfold RNotes.PartII.Chapter06.Entry_6_3_9.cubicTerm c629Theta
  rw [pow_mul (-1:ℂ) 3 n,show (-1:ℂ)^(3:ℕ) = -1 by norm_num]
  ring

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1))) ∧
    ch6HasCF true 1 ((fun n => q ^ (2 * n) - q ^ n)) (fun _ => 1)
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (2 * n + 1))) := by
  refine ⟨c629_theta_summable q hq,?_⟩
  have hne : c629T q 0≠0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q^2) hq
      (c629_disk q hq 2 (by decide))
  have hratio : c629T q 1/c629T q 0 =
      (∑' n : ℕ, c629Theta q n) := by
    rw [c629_initial q hq,c629_residual q hq]
    rw [mul_comm (c629T q 0),mul_div_cancel_right₀ _ hne]
  obtain ⟨C,hC0,hC⟩ := c629M_bound q hq
  have ha : Tendsto (fun n : ℕ => (c629S q n).1.2) atTop (𝓝 (c629T q 0)) :=
    c629_extract q hq (fun n => (c629S q n).1.2) (fun n => (c629S q n).1.1)
      (c629T q 0) C hC0 (fun n => (c629S_bound q n).1.trans (hC n))
      (fun n => (c629_invariants q hq n).1)
  have hb : Tendsto (fun n : ℕ => (c629S q n).2.2) atTop (𝓝 (c629T q 1)) :=
    c629_extract q hq (fun n => (c629S q n).2.2) (fun n => (c629S q n).2.1)
      (c629T q 1) C hC0 (fun n => (c629S_bound q n).2.2.1.trans (hC n))
      (fun n => (c629_invariants q hq n).2)
  have hlim := hb.div ha hne
  rw [hratio] at hlim
  change ch6HasCF true 1 (c629u q) (fun _ => 1) (∑' n : ℕ, c629Theta q n)
  unfold ch6HasCF
  simp only [if_true,one_mul]
  exact ⟨ha.eventually_ne hne,hlim⟩
