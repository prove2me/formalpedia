-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:05.837147+00:00
-- url     : https://prove2.me/submissions/3c97114e-3f71-4424-8161-7fd6ce2a246d

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_40.hex_f5.Def_RamanujanLostNotebook_PartI_ch06_ch6MainNum
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_2`

Title: Special continued fraction 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.2, p. 151, eq. (6.2.25).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

-- The cleared normalized series, with no division by a b-dependent factor.
private def c622T (b l q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity ((-b*q)*q^n) q *
    (l^n*q^(n^2)/Upstream.finiteQPoch q q n)

private def c622P (b l q : ℂ) : ℂ := ∑' n : ℕ, c622T b l q n

private lemma c622_summable (b l q : ℂ) (hq : ‖q‖ < 1) :
    Summable (c622T b l q) := by
  have ht := tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  apply ((Entry_1_6_1.squareTerm_summable l q hq).norm.mul_left C).of_norm_bounded
  intro n
  change ‖qPochhammerInfinity ((-b*q)*q^n) q * Entry_1_6_1.squareTerm l q n‖ ≤
    C * ‖Entry_1_6_1.squareTerm l q n‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (hC (qPochhammerInfinity ((-b*q)*q^n) q) ⟨n,rfl⟩)
    (norm_nonneg _)

private lemma c622_factor_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    1-q^(n+1) ≠ 0 := by
  have h : ‖q^(n+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  intro hz
  have he : q^(n+1) = 1 := (sub_eq_zero.mp hz).symm
  rw [he] at h
  simpa using h

private lemma c622_term_l (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c622T b l q (n+1) - c622T b (l*q) q (n+1) =
      l*q*c622T (b*q) (l*q^2) q n := by
  have hd := finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n
  have hf := c622_factor_ne q hq n
  have hp : (-b*q)*q^(n+1) = (-(b*q)*q)*q^n := by rw [pow_succ]; ring
  have he : q^((n+1)^2) = q^(n^2)*q^(2*n)*q := by
    rw [show (n+1)^2=n^2+2*n+1 by ring, pow_add, pow_add, pow_one]
  have hden : Upstream.finiteQPoch q q (n+1) =
      Upstream.finiteQPoch q q n * (1-q^(n+1)) := by
    rw [Upstream.finiteQPoch_succ, pow_succ' q n]
  simp only [c622T, hp, hden, he, mul_pow, pow_succ l n, ← pow_mul]
  field_simp [hd,hf] <;> ring

private lemma c622_P_l (b l q : ℂ) (hq : ‖q‖ < 1) :
    c622P b l q = c622P b (l*q) q + l*q*c622P (b*q) (l*q^2) q := by
  have h1 := c622_summable b l q hq
  have h2 := c622_summable b (l*q) q hq
  have hzero : c622T b l q 0-c622T b (l*q) q 0=0 := by
    simp [c622T, Upstream.finiteQPoch_zero]
  have hd : c622P b l q-c622P b (l*q) q =
      l*q*c622P (b*q) (l*q^2) q := by
    calc
      _ = ∑' n : ℕ, (c622T b l q n-c622T b (l*q) q n) :=
        (h1.tsum_sub h2).symm
      _ = ∑' n : ℕ, (c622T b l q (n+1)-c622T b (l*q) q (n+1)) := by
        have h := (h1.sub h2).tsum_eq_zero_add
        simpa only [hzero,zero_add] using h
      _ = ∑' n : ℕ, l*q*c622T (b*q) (l*q^2) q n :=
        tsum_congr (c622_term_l b l q hq)
      _ = _ := by rw [c622P,tsum_mul_left]
  linear_combination hd

private lemma c622_term_b (b l q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c622T b l q n = c622T (b*q) l q n +
      b*q*c622T (b*q) (l*q) q n := by
  have h := qPochhammerInfinity_eq_finite_mul_shift ((-b*q)*q^n) q hq 1
  simp only [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero,
    pow_zero, mul_one, one_mul, pow_one] at h
  rw [show ((-b*q)*q^n)*q = (-(b*q)*q)*q^n by ring,
    show 1-(-b*q)*q^n=1+b*q*q^n by ring] at h
  simp only [c622T,h,mul_pow]
  ring

private lemma c622_P_b (b l q : ℂ) (hq : ‖q‖ < 1) :
    c622P b l q = c622P (b*q) l q + b*q*c622P (b*q) (l*q) q := by
  have h1 := c622_summable (b*q) l q hq
  have h2 := (c622_summable (b*q) (l*q) q hq).mul_left (b*q)
  unfold c622P
  calc
    _ = ∑' n : ℕ, (c622T (b*q) l q n+b*q*c622T (b*q) (l*q) q n) :=
      tsum_congr (c622_term_b b l q hq)
    _ = _ := by rw [h1.tsum_add h2,tsum_mul_left]

-- The even step follows by eliminating the three intermediate series.
private lemma c622_P_even (b l q : ℂ) (hq : ‖q‖ < 1) :
    c622P b (l*q) q = c622P (b*q) (l*q^2) q +
      (b*q+l*q^2)*c622P (b*q) (l*q^3) q := by
  have h1 := c622_P_b b (l*q) q hq
  have h2 := c622_P_l (b*q) (l*q) q hq
  have h3 := c622_P_l (b*q) (l*q^2) q hq
  have h4 := c622_P_b (b*q) (l*q^3) q hq
  have hb : (b*q)*q=b*q^2 := by ring
  have hl2 : (l*q)*q=l*q^2 := by ring
  have hl3 : (l*q)*q^2=l*q^3 := by ring
  have hl3' : (l*q^2)*q=l*q^3 := by ring
  have hl4 : (l*q^2)*q^2=l*q^4 := by ring
  have hl4' : (l*q^3)*q=l*q^4 := by ring
  rw [hl2] at h1
  rw [hl2,hl3,hb] at h2
  rw [hl3',hl4,hb] at h3
  rw [hb,hl4'] at h4
  linear_combination h1 + h2 + b*q*h3 - l*q^2*h4

private def c622F (a q : ℂ) (n : ℕ) : ℂ :=
  c622P (q^(n/2)) (a*q^n) q

private lemma c622_F_step (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c622F a q n = c622F a q (n+1) +
      ch6MainNum 0 1 a q (n+1)*c622F a q (n+2) := by
  by_cases h : n%2=0
  · have ho : (n+1)%2=1 := by omega
    have h1 : (n+1)/2=n/2 := by omega
    have h2 : (n+2)/2=n/2+1 := by omega
    unfold c622F ch6MainNum
    rw [if_pos ho, zero_mul, zero_add,h1,h2,pow_succ q (n/2),
      show a*q^(n+1)=(a*q^n)*q by rw [pow_succ]; ring,
      show a*q^(n+2)=(a*q^n)*q^2 by rw [pow_add]; ring]
    exact c622_P_l (q^(n/2)) (a*q^n) q hq
  · have ho : (n+1)%2≠1 := by omega
    have h1 : (n+1)/2=n/2+1 := by omega
    have h2 : (n+2)/2=n/2+1 := by omega
    have he (k : ℕ) (hk : k≤3) : n+k = (n-1)+(k+1) := by omega
    have hl0 : a*q^n=(a*q^(n-1))*q := by
      calc
        a*q^n = a*q^((n-1)+1) := by rw [show n-1+1=n by omega]
        _ = _ := by rw [pow_succ q (n-1)] <;> ring
    have hl1 : a*q^(n+1)=(a*q^(n-1))*q^2 := by
      rw [he 1 (by decide),pow_add]; ring
    have hl2 : a*q^(n+2)=(a*q^(n-1))*q^3 := by
      rw [he 2 (by decide),pow_add]; ring
    unfold c622F ch6MainNum
    rw [if_neg ho,one_mul,h1,h2,pow_succ q (n/2),hl0,hl1,hl2]
    exact c622_P_even (q^(n/2)) (a*q^(n-1)) q hq

private lemma c622_term_tail (a q : ℂ) (n j : ℕ) :
    c622T (q^(n/2)) (a*q^n) q j =
      qPochhammerInfinity ((-q)*q^(n/2+j)) q *
        (q^(n*j)*Entry_1_6_1.squareTerm a q j) := by
  unfold c622T Entry_1_6_1.squareTerm
  rw [show (-(q^(n/2))*q)*q^j=(-q)*q^(n/2+j) by rw [pow_add]; ring,
    mul_pow,← pow_mul]
  ring

private lemma c622_F_limit (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c622F a q) atTop (nhds 1) := by
  let K : ℕ → ℂ := fun k => qPochhammerInfinity ((-q)*q^k) q
  have hK : Tendsto K atTop (nhds 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow (-q) q hq
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ hK).exists_norm_le
  have hCb (j : ℕ) : ‖K j‖ ≤ C := hC (K j) ⟨j,rfl⟩
  have hC0 : 0≤C := (norm_nonneg (K 0)).trans (hCb 0)
  have hidx (j : ℕ) : Tendsto (fun n : ℕ => n/2+j) atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨2*k,?_⟩
    intro n hn
    omega
  have hpt (j : ℕ) :
      Tendsto (fun n : ℕ => c622T (q^(n/2)) (a*q^n) q j)
        atTop (nhds (if j=0 then 1 else 0)) := by
    have hKj := hK.comp (hidx j)
    by_cases hj : j=0
    · subst j
      simpa [Function.comp_def,K,c622_term_tail,Entry_1_6_1.squareTerm,
        Upstream.finiteQPoch_zero] using hKj
    · have hm : Tendsto (fun n : ℕ => n*j) atTop atTop := by
        refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k,?_⟩
        intro n hn
        exact hn.trans (by simpa using Nat.mul_le_mul_left n (show 1≤j by omega))
      have hp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hm
      have ht := hKj.mul (hp.mul_const (Entry_1_6_1.squareTerm a q j))
      simpa only [Function.comp_def,K,c622_term_tail,zero_mul,mul_zero,if_neg hj] using ht
  have hmajor : Summable (fun j : ℕ => C*‖Entry_1_6_1.squareTerm a q j‖) :=
    (Entry_1_6_1.squareTerm_summable a q hq).norm.mul_left C
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      ‖c622T (q^(n/2)) (a*q^n) q j‖ ≤ C*‖Entry_1_6_1.squareTerm a q j‖ := by
    refine Eventually.of_forall fun n j => ?_
    rw [c622_term_tail,norm_mul,norm_mul,norm_pow]
    have hb : ‖q‖^(n*j) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc
      _ ≤ C*(1*‖Entry_1_6_1.squareTerm a q j‖) :=
        mul_le_mul (hCb (n/2+j)) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
          (mul_nonneg (pow_nonneg (norm_nonneg q) _) (norm_nonneg _)) hC0
      _ = _ := by ring
  have hlim := tendsto_tsum_of_dominated_convergence hmajor hpt hdom
  have hsum : (∑' j : ℕ, if j=0 then (1:ℂ) else 0)=1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [hj]
  rw [hsum] at hlim
  change Tendsto (fun n : ℕ => ∑' j : ℕ, c622T (q^(n/2)) (a*q^n) q j)
    atTop (nhds 1)
  exact hlim

-- At b=1 the denominator splits into the even Euler product.
private lemma c622_P_one (l q : ℂ) (hq : ‖q‖ < 1) (hq0 : q≠0) :
    c622P 1 l q = qPochhammerInfinity (-q) q *
      qPochhammerInfinity (-l*q) (q^2) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hterm (n : ℕ) : c622T 1 l q n =
      qPochhammerInfinity (-q) q *
        Entry_1_4_6.eulerParameterTerm (q^2) (l/q) n := by
    rw [Entry_1_4_8.eulerCoefficient_eq_source l q hq0 n]
    have hs := qPochhammerInfinity_eq_finite_mul_shift (-q) q hq n
    have hm := finiteQPoch_mul_neg q q n
    have h1 := finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n
    have h2 := finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq n
    simp only [c622T,neg_mul,one_mul]
    rw [hs,← hm]
    field_simp [h1,h2] <;> ring
  unfold c622P
  calc
    _ = ∑' n : ℕ, qPochhammerInfinity (-q) q *
        Entry_1_4_6.eulerParameterTerm (q^2) (l/q) n := tsum_congr hterm
    _ = _ := by
      rw [tsum_mul_left,← Entry_1_4_6.eulerParameterSeries,
        Entry_1_4_6.eulerParameterSeries_eq_product (q^2) (l/q) hq2,
        show -(l/q)*q^2 = -l*q by field_simp [hq0] <;> ring]

private lemma c622_u_odd (a q : ℂ) (k : ℕ) :
    ch6MainNum 0 1 a q (2*k+1)=a*q^(2*k+1) := by
  simp [ch6MainNum,show (2*k+1)%2=1 by omega]

private lemma c622_u_even (a q : ℂ) (k : ℕ) :
    ch6MainNum 0 1 a q (2*k+2)=q^(k+1)+a*q^(2*k+2) := by
  simp [ch6MainNum,show (2*k+2)%2=0 by omega,show (2*k+2)/2=k+1 by omega]

private lemma c622_u_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖ch6MainNum 0 1 a q (n+1)‖) := by
  have hg := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (1+‖a‖)
  apply Summable.even_add_odd
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
    intro k
    change ‖ch6MainNum 0 1 a q (2*k+1)‖ ≤ (1+‖a‖)*‖q‖^k
    rw [c622_u_odd,norm_mul,norm_pow]
    have hb := pow_le_pow_of_le_one (norm_nonneg q) hq.le (show k≤2*k+1 by omega)
    calc
      _ ≤ ‖a‖*‖q‖^k := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ _ := by nlinarith [pow_nonneg (norm_nonneg q) k]
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
    intro k
    change ‖ch6MainNum 0 1 a q (2*k+2)‖ ≤ (1+‖a‖)*‖q‖^k
    rw [c622_u_even]
    calc
      _ ≤ ‖q^(k+1)‖+‖a*q^(2*k+2)‖ := norm_add_le _ _
      _ = ‖q‖^(k+1)+‖a‖*‖q‖^(2*k+2) := by rw [norm_mul,norm_pow,norm_pow]
      _ ≤ ‖q‖^k+‖a‖*‖q‖^k := add_le_add
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)) (norm_nonneg _))
      _ = _ := by ring

private abbrev c622C (u : ℕ → ℂ) (n : ℕ) :=
  ch6Continuants u (fun _ => 1) n

-- All four state coordinates are uniformly bounded for summable numerators.
private lemma c622_bound (u : ℕ → ℂ)
    (hs : Summable (fun n : ℕ => ‖u (n+1)‖)) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖(c622C u n).1.1‖ ≤ C ∧ ‖(c622C u n).1.2‖ ≤ C ∧
      ‖(c622C u n).2.1‖ ≤ C ∧ ‖(c622C u n).2.2‖ ≤ C := by
  let D : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, (1+‖u (k+1)‖)
  have hs' : Summable (fun k : ℕ => ‖(‖u (k+1)‖ : ℝ)‖) := by
    apply hs.congr
    intro k
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hp : Multipliable (fun k : ℕ => (1:ℝ)+‖u (k+1)‖) :=
    multipliable_one_add_of_summable hs'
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
  have hfinite (n : ℕ) :
      ‖(c622C u n).1.1‖ ≤ D n ∧ ‖(c622C u n).1.2‖ ≤ D n ∧
      ‖(c622C u n).2.1‖ ≤ D n ∧ ‖(c622C u n).2.2‖ ≤ D n := by
    induction n with
    | zero => simp [c622C,ch6Continuants,D]
    | succ n ih =>
      obtain ⟨h1,h2,h3,h4⟩ := ih
      change ‖(c622C u n).1.2‖ ≤ D (n+1) ∧
        ‖1*(c622C u n).1.2+u (n+1)*(c622C u n).1.1‖ ≤ D (n+1) ∧
        ‖(c622C u n).2.2‖ ≤ D (n+1) ∧
        ‖1*(c622C u n).2.2+u (n+1)*(c622C u n).2.1‖ ≤ D (n+1)
      simp only [one_mul]
      exact ⟨h2.trans (hmono n), hstep n _ _ h1 h2,
        h4.trans (hmono n), hstep n _ _ h3 h4⟩
  refine ⟨C,fun n => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hfinite n
  exact ⟨h1.trans (hDle n),h2.trans (hDle n),
    h3.trans (hDle n),h4.trans (hDle n)⟩

private lemma c622_invariant (u F : ℕ → ℂ)
    (hF : ∀ n : ℕ, F n=F (n+1)+u (n+1)*F (n+2)) (n : ℕ) :
    (c622C u n).1.2*F (n+1)+(c622C u n).1.1*(u (n+1)*F (n+2))=F 0 ∧
    (c622C u n).2.2*F (n+1)+(c622C u n).2.1*(u (n+1)*F (n+2))=F 1 := by
  induction n with
  | zero =>
    constructor
    · simpa [c622C,ch6Continuants] using (hF 0).symm
    · simp [c622C,ch6Continuants]
  | succ n ih =>
    change ((1*(c622C u n).1.2+u (n+1)*(c622C u n).1.1)*F (n+2)+
        (c622C u n).1.2*(u (n+2)*F (n+3))=F 0) ∧
      ((1*(c622C u n).2.2+u (n+1)*(c622C u n).2.1)*F (n+2)+
        (c622C u n).2.2*(u (n+2)*F (n+3))=F 1)
    constructor
    · linear_combination ih.1 - (c622C u n).1.2*hF (n+1)
    · linear_combination ih.2 - (c622C u n).2.2*hF (n+1)

private lemma c622_mul_zero (X Y : ℕ → ℂ) (C : ℝ)
    (hX : ∀ n, ‖X n‖≤C) (hY : Tendsto Y atTop (nhds 0)) :
    Tendsto (fun n => X n*Y n) atTop (nhds 0) := by
  apply squeeze_zero_norm (a := fun n => C*‖Y n‖)
  · intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hX n) (norm_nonneg _)
  · have h := hY.norm
    simpa only [norm_zero,mul_zero] using h.const_mul C

private lemma c622_column_limit (u F X Y : ℕ → ℂ) (v : ℂ) (C : ℝ)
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
    have hc : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (nhds 1) :=
      tendsto_const_nhds
    simpa only [sub_self] using hc.sub hF1
  have hprod : Tendsto (fun n : ℕ => u (n+1)*F (n+2)) atTop (nhds 0) := by
    simpa using hu0.mul hF2
  have h1 := c622_mul_zero X (fun n => 1-F (n+1)) C hX hdiff
  have h2 := c622_mul_zero Y (fun n => u (n+1)*F (n+2)) C hY hprod
  have hz : Tendsto (fun n => X n-v) atTop (nhds 0) := by
    apply (show Tendsto (fun n => X n*(1-F (n+1))-Y n*(u (n+1)*F (n+2)))
        atTop (nhds 0) by simpa using h1.sub h2).congr'
    exact Eventually.of_forall fun n => by rw [← hinv n]; ring
  simpa only [sub_add_cancel,zero_add] using hz.add_const v

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology
theorem solution (a q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, 1 + a * q ^ (2 * k + 1) ≠ 0) :
    ch6HasCF true 1 (ch6MainNum 0 1 a q) (fun _ => 1)
      (qPochInf (-a * q ^ 2) (q ^ 2) / qPochInf (-a * q) (q ^ 2)) := by
  by_cases hq0 : q=0
  · subst q
    have hu (n : ℕ) : ch6MainNum 0 1 a 0 (n+1)=0 := by
      unfold ch6MainNum
      by_cases h : (n+1)%2=1
      · simp [h,zero_pow (show n+1≠0 by omega)]
      · have hn : (n+1)/2≠0 := by omega
        simp [h,zero_pow hn,zero_pow (show n+1≠0 by omega)]
    have hc (n : ℕ) :
        (c622C (ch6MainNum 0 1 a 0) n).1.2=1 ∧
        (c622C (ch6MainNum 0 1 a 0) n).2.2=1 := by
      induction n with
      | zero => simp [c622C,ch6Continuants]
      | succ n ih =>
        change (1*(c622C (ch6MainNum 0 1 a 0) n).1.2+
            ch6MainNum 0 1 a 0 (n+1)*(c622C (ch6MainNum 0 1 a 0) n).1.1=1) ∧
          (1*(c622C (ch6MainNum 0 1 a 0) n).2.2+
            ch6MainNum 0 1 a 0 (n+1)*(c622C (ch6MainNum 0 1 a 0) n).2.1=1)
        simp [hu,ih.1,ih.2]
    unfold ch6HasCF
    simp only [if_true,one_mul]
    constructor
    · exact Eventually.of_forall fun n => by
        change (c622C (ch6MainNum 0 1 a 0) n).1.2≠0
        rw [(hc n).1]
        exact one_ne_zero
    · have he : (fun n : ℕ => (c622C (ch6MainNum 0 1 a 0) n).2.2 /
          (c622C (ch6MainNum 0 1 a 0) n).1.2) = fun _ => (1:ℂ) := by
        funext n
        rw [(hc n).1,(hc n).2]
        simp
      change Tendsto (fun n : ℕ => (c622C (ch6MainNum 0 1 a 0) n).2.2 /
        (c622C (ch6MainNum 0 1 a 0) n).1.2) atTop _
      rw [he]
      simpa [qPochInf] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1:ℂ)) atTop (nhds 1))
  · let u := ch6MainNum 0 1 a q
    let F := c622F a q
    have hu : Summable (fun n : ℕ => ‖u (n+1)‖) := c622_u_summable a q hq
    have hF : Tendsto F atTop (nhds 1) := c622_F_limit a q hq
    have hrec : ∀ n : ℕ, F n=F (n+1)+u (n+1)*F (n+2) := c622_F_step a q hq
    obtain ⟨C,hC⟩ := c622_bound u hu
    have hA := c622_column_limit u F
      (fun n => (c622C u n).1.2) (fun n => (c622C u n).1.1) (F 0) C
      hu hF (fun n => (hC n).2.1) (fun n => (hC n).1)
      (fun n => (c622_invariant u F hrec n).1)
    have hB := c622_column_limit u F
      (fun n => (c622C u n).2.2) (fun n => (c622C u n).2.1) (F 1) C
      hu hF (fun n => (hC n).2.2.2) (fun n => (hC n).2.2.1)
      (fun n => (c622_invariant u F hrec n).2)
    have hq2 : ‖q^2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have hF0 : F 0=qPochhammerInfinity (-q) q *
        qPochhammerInfinity (-a*q) (q^2) := by
      simpa [F,c622F] using c622_P_one a q hq hq0
    have hF1 : F 1=qPochhammerInfinity (-q) q *
        qPochhammerInfinity (-a*q^2) (q^2) := by
      have h := c622_P_one (a*q) q hq hq0
      rw [show -(a*q)*q=-a*q^2 by ring] at h
      simpa [F,c622F] using h
    have hcommon : qPochhammerInfinity (-q) q≠0 := by
      apply qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
      exact finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq
    have hodd : qPochhammerInfinity (-a*q) (q^2)≠0 := by
      apply qPochhammerInfinity_ne_zero (-a*q) (q^2) hq2
      intro k
      unfold qPochhammerFactor
      rw [show 1-(-a*q)*(q^2)^k=1+a*q^(2*k+1) by
        rw [← pow_mul,pow_succ]; ring]
      exact ha k
    have hne : F 0≠0 := by rw [hF0]; exact mul_ne_zero hcommon hodd
    have hratio : F 1/F 0 =
        qPochInf (-a*q^2) (q^2) / qPochInf (-a*q) (q^2) := by
      rw [hF0,hF1]
      change (qPochhammerInfinity (-q) q*qPochhammerInfinity (-a*q^2) (q^2)) /
        (qPochhammerInfinity (-q) q*qPochhammerInfinity (-a*q) (q^2)) =
        qPochhammerInfinity (-a*q^2) (q^2)/qPochhammerInfinity (-a*q) (q^2)
      field_simp [hcommon,hodd] <;> ring
    unfold ch6HasCF
    simp only [if_true,one_mul]
    constructor
    · exact hA.eventually_ne hne
    · rw [← hratio]
      exact hB.div hA hne
