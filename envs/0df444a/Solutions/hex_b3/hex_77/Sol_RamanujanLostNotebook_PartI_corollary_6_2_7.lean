-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:51:39.748957+00:00
-- url     : https://prove2.me/submissions/c1649f44-0a81-4763-81cc-103d793de8b7

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
import Definitions.hex_cc.hex_cc.Def_RNotes_PartII_Chapter04_Entry_4_2_11
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_7`

Title: Special continued fraction 7.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.7, p. 154, eq. (6.2.37).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartII
open Filter
open scoped BigOperators Topology

noncomputable section

private abbrev c627Q (q : ℂ) : ℂ := q^2
private abbrev c627D (q : ℂ) (k : ℕ) :=
  Upstream.finiteQPoch (c627Q q) (c627Q q) k

private def c627P (q : ℂ) (m k : ℕ) : ℂ :=
  Upstream.finiteQPoch ((-q)*(c627Q q)^m) (c627Q q) k

private def c627W (q : ℂ) (p : ℕ) : ℂ :=
  qPochhammerInfinity ((-c627Q q)*(c627Q q)^p) (c627Q q)

private def c627Term (q : ℂ) (m p r k : ℕ) : ℂ :=
  q^(k^2)*(c627Q q)^(r*k)*c627P q m k*c627W q (p+k)/c627D q k

private def c627H (q : ℂ) (m p r : ℕ) : ℂ :=
  ∑' k : ℕ, c627Term q m p r k

private lemma c627_disk (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma c627_Qdisk (q : ℂ) (hq : ‖q‖ < 1) : ‖c627Q q‖ < 1 :=
  c627_disk q hq 2 (by decide)

private lemma c627_P_head (q : ℂ) (m k : ℕ) :
    c627P q m (k+1) = (1+q*(c627Q q)^m)*c627P q (m+1) k := by
  unfold c627P
  rw [finiteQPoch_succ_head]
  rw [show 1-(-q)*(c627Q q)^m=1+q*(c627Q q)^m by ring,
    show ((-q)*(c627Q q)^m)*c627Q q=(-q)*(c627Q q)^(m+1) by
      rw [pow_succ] <;> ring]

private lemma c627_P_last (q : ℂ) (m k : ℕ) :
    c627P q m (k+1) = c627P q m k*(1+q*(c627Q q)^(m+k)) := by
  unfold c627P
  rw [Upstream.finiteQPoch_succ]
  rw [show 1-((-q)*(c627Q q)^m)*(c627Q q)^k=
    1+q*(c627Q q)^(m+k) by rw [pow_add]; ring]

private lemma c627_Wstep (q : ℂ) (hq : ‖q‖ < 1) (p : ℕ) :
    c627W q p = (1+(c627Q q)^(p+1))*c627W q (p+1) := by
  have h := qPochhammerInfinity_one_step
    ((-c627Q q)*(c627Q q)^p) (c627Q q) (c627_Qdisk q hq)
  rw [show 1-(-c627Q q)*(c627Q q)^p=1+(c627Q q)^(p+1) by
    rw [pow_succ]; ring,
    show ((-c627Q q)*(c627Q q)^p)*c627Q q=
      (-c627Q q)*(c627Q q)^(p+1) by rw [pow_succ]; ring] at h
  unfold c627W
  exact h

private lemma c627_Wlim (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c627W q) atTop (𝓝 1) :=
  tendsto_qPochhammerInfinity_parameter_qpow (-c627Q q) (c627Q q)
    (c627_Qdisk q hq)

private lemma c627_Pbound (q : ℂ) (hq : ‖q‖ < 1) (m k : ℕ) :
    ‖c627P q m k‖ ≤ (2:ℝ)^k := by
  induction k with
  | zero => simp [c627P,Upstream.finiteQPoch_zero]
  | succ k ih =>
    have hQ := c627_Qdisk q hq
    have hp : ‖q*(c627Q q)^(m+k)‖ ≤ 1 := by
      rw [norm_mul,norm_pow]
      calc
        _ ≤ 1*1 := mul_le_mul hq.le
          (pow_le_one₀ (norm_nonneg _) hQ.le) (by positivity) (by norm_num)
        _ = _ := one_mul _
    have hf : ‖1+q*(c627Q q)^(m+k)‖ ≤ 2 := by
      calc
        _ ≤ ‖(1:ℂ)‖+‖q*(c627Q q)^(m+k)‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_one]; linarith
    rw [c627_P_last,norm_mul,pow_succ]
    exact mul_le_mul ih hf (norm_nonneg _) (by positivity)

private lemma c627_bounds (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C K : ℝ, 0≤C ∧ 0≤K ∧
      (∀ k : ℕ, ‖(c627D q k)⁻¹‖≤C) ∧
      (∀ p : ℕ, ‖c627W q p‖≤K) := by
  obtain ⟨C,hC0,hC⟩ := Chapter07.EulerExpansion.inv_bound
    (c627Q q) (c627_Qdisk q hq)
  obtain ⟨K,hK⟩ := (Metric.isBounded_range_of_tendsto
    (c627W q) (c627_Wlim q hq)).exists_norm_le
  exact ⟨C,K,hC0,(norm_nonneg _).trans (hK _ ⟨0,rfl⟩),
    hC,fun p => hK _ ⟨p,rfl⟩⟩

-- The more precise majorant is retained for the pointwise tail limit.
private lemma c627_bound_term (q : ℂ) (hq : ‖q‖ < 1) (C K : ℝ)
    (hC0 : 0≤C) (hK0 : 0≤K) (hC : ∀ k, ‖(c627D q k)⁻¹‖≤C)
    (hK : ∀ p, ‖c627W q p‖≤K) (m p r k : ℕ) :
    ‖c627Term q m p r k‖ ≤
      ((C*K)*((2:ℝ)^k*‖q^(k^2)‖))*‖(c627Q q)^(r*k)‖ := by
  rw [c627Term,div_eq_mul_inv,norm_mul,norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ (‖q^(k^2)‖*‖(c627Q q)^(r*k)‖*(2:ℝ)^k*K)*C :=
      mul_le_mul
        (mul_le_mul
          (mul_le_mul_of_nonneg_left (c627_Pbound q hq m k) (by positivity))
          (hK (p+k)) (norm_nonneg _) (by positivity))
        (hC k) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma c627_major (q : ℂ) (hq : ‖q‖ < 1) (C K : ℝ) :
    Summable (fun k : ℕ => (C*K)*((2:ℝ)^k*‖q^RNotesQseries.triangular k‖)) :=
  (Chapter01.EntirePochSeries.summable_pow_mul_triangular 2 q (by norm_num) hq).mul_left (C*K)

private lemma c627_major_le (q : ℂ) (hq : ‖q‖ < 1) (C K : ℝ)
    (hC0 : 0≤C) (hK0 : 0≤K) (hC : ∀ k, ‖(c627D q k)⁻¹‖≤C)
    (hK : ∀ p, ‖c627W q p‖≤K) (m p r k : ℕ) :
    ‖c627Term q m p r k‖ ≤
      (C*K)*((2:ℝ)^k*‖q^RNotesQseries.triangular k‖) := by
  have hp : ‖(c627Q q)^(r*k)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (c627_Qdisk q hq).le
  calc
    _ ≤ ((C*K)*((2:ℝ)^k*‖q^(k^2)‖))*‖(c627Q q)^(r*k)‖ :=
      c627_bound_term q hq C K hC0 hK0 hC hK m p r k
    _ ≤ ((C*K)*((2:ℝ)^k*‖q^(k^2)‖))*1 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Chapter01.Entry_1_4_6.norm_sqPower_le_triangularPower q hq k)
          (by positivity)) (by positivity)

private lemma c627_summable (q : ℂ) (hq : ‖q‖ < 1) (m p r : ℕ) :
    Summable (c627Term q m p r) := by
  obtain ⟨C,K,hC0,hK0,hC,hK⟩ := c627_bounds q hq
  exact (c627_major q hq C K).of_norm_bounded
    (c627_major_le q hq C K hC0 hK0 hC hK m p r)

private lemma c627_Dstep (q : ℂ) (k : ℕ) :
    c627D q (k+1) = c627D q k*(1-(c627Q q)^(k+1)) := by
  change Upstream.finiteQPoch (c627Q q) (c627Q q) (k+1) = _
  rw [Upstream.finiteQPoch_succ,pow_succ' (c627Q q) k]

private lemma c627_Dne (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    c627D q k ≠ 0 :=
  finiteEulerPochhammer_ne_zero (c627Q q) (c627_Qdisk q hq) k

private lemma c627_facne (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    1-(c627Q q)^(k+1) ≠ 0 := by
  have h := eulerPochhammerFactor_ne_zero (c627Q q) (c627_Qdisk q hq) k
  change 1-(c627Q q)*(c627Q q)^k ≠ 0 at h
  rw [← pow_succ'] at h
  exact h

private lemma c627_shiftPow (q : ℂ) (r k : ℕ) :
    q^((k+1)^2)*(c627Q q)^(r*(k+1)) =
      q*(c627Q q)^r*(q^(k^2)*(c627Q q)^((r+1)*k)) := by
  have hs : q^((k+1)^2)=q^(k^2)*q*(c627Q q)^k := by
    rw [show (k+1)^2=k^2+1+2*k by ring,
      pow_add q (k^2+1) (2*k),pow_add q (k^2) 1,pow_one,pow_mul q 2 k]
  rw [hs,show r*(k+1)=r*k+r by ring,show (r+1)*k=r*k+k by ring,
    pow_add (c627Q q) (r*k) r,pow_add (c627Q q) (r*k) k]
  ring

private lemma c627_shiftPow' (q : ℂ) (r k : ℕ) :
    q^((k+1)^2)*(c627Q q)^((r+1)*(k+1)) =
      (q*(c627Q q)^r*(q^(k^2)*(c627Q q)^((r+1)*k)))*(c627Q q)^(k+1) := by
  rw [show (r+1)*(k+1)=r*(k+1)+(k+1) by ring,pow_add]
  rw [← mul_assoc,c627_shiftPow]

-- Index shift in the monomial weight.
private lemma c627_term_r (q : ℂ) (hq : ‖q‖ < 1) (m p r k : ℕ) :
    c627Term q m p r (k+1)-c627Term q m p (r+1) (k+1) =
      (q*(c627Q q)^r*(1+q*(c627Q q)^m))*c627Term q (m+1) (p+1) (r+1) k := by
  have hD := c627_Dne q hq k
  have hf := c627_facne q hq k
  unfold c627Term
  rw [c627_shiftPow q r k,c627_shiftPow' q r k,c627_P_head q m k,c627_Dstep,
    show p+(k+1)=p+1+k by omega]
  field_simp [hD,hf] <;> ring

-- Index shift in the finite numerator.
private lemma c627_term_m (q : ℂ) (hq : ‖q‖ < 1) (m p r k : ℕ) :
    c627Term q m p r (k+1)-c627Term q (m+1) p r (k+1) =
      (c627Q q)^(m+r+1)*c627Term q (m+1) (p+1) (r+1) k := by
  have hD := c627_Dne q hq k
  have hf := c627_facne q hq k
  have hpow : (c627Q q)^(m+1+k)=(c627Q q)^m*(c627Q q)^(k+1) := by
    rw [← pow_add]
    congr 1
    omega
  have hc : (c627Q q)^(m+r+1)=q*q*(c627Q q)^m*(c627Q q)^r := by
    rw [pow_succ,pow_add]
    change (c627Q q)^m*(c627Q q)^r*(q^2)=_
    ring
  unfold c627Term
  rw [c627_shiftPow q r k,c627_P_head q m k,c627_P_last q (m+1) k,
    hpow,c627_Dstep,show p+(k+1)=p+1+k by omega,hc]
  field_simp [hD,hf] <;> ring

-- Index shift in the infinite-product tail.
private lemma c627_term_p (q : ℂ) (hq : ‖q‖ < 1) (m p r k : ℕ) :
    c627Term q m p r k =
      c627Term q m (p+1) r k+(c627Q q)^(p+1)*c627Term q m (p+1) (r+1) k := by
  have hp : (c627Q q)^(p+k+1)=(c627Q q)^(p+1)*(c627Q q)^k := by
    rw [← pow_add]
    congr 1
    omega
  have hr : (c627Q q)^((r+1)*k)=(c627Q q)^(r*k)*(c627Q q)^k := by
    rw [← pow_add]
    congr 1
    ring
  unfold c627Term
  rw [c627_Wstep q hq (p+k),hp,hr,show p+k+1=p+1+k by omega]
  ring

private lemma c627_sum_shift (f g h : ℕ → ℂ) (c : ℂ)
    (hf : Summable f) (hg : Summable g) (hzero : f 0-g 0=0)
    (hstep : ∀ k, f (k+1)-g (k+1)=c*h k) :
    (∑' k : ℕ, f k) = (∑' k : ℕ, g k)+c*(∑' k : ℕ, h k) := by
  have hd : (∑' k : ℕ, f k)-(∑' k : ℕ, g k)=c*(∑' k : ℕ, h k) := by
    rw [← hf.tsum_sub hg]
    calc
      _ = ∑' k : ℕ, (f (k+1)-g (k+1)) := by
        have ht := (hf.sub hg).tsum_eq_zero_add
        simpa only [hzero,zero_add] using ht
      _ = ∑' k : ℕ, c*h k := tsum_congr hstep
      _ = _ := by rw [tsum_mul_left]
  linear_combination hd

private lemma c627_Hr (q : ℂ) (hq : ‖q‖ < 1) (m p r : ℕ) :
    c627H q m p r =
      c627H q m p (r+1)+(q*(c627Q q)^r*(1+q*(c627Q q)^m))*
        c627H q (m+1) (p+1) (r+1) := by
  unfold c627H
  exact c627_sum_shift _ _ _ _ (c627_summable q hq m p r)
    (c627_summable q hq m p (r+1))
    (by simp [c627Term,c627P,Upstream.finiteQPoch_zero])
    (c627_term_r q hq m p r)

private lemma c627_Hm (q : ℂ) (hq : ‖q‖ < 1) (m p r : ℕ) :
    c627H q m p r =
      c627H q (m+1) p r+(c627Q q)^(m+r+1)*c627H q (m+1) (p+1) (r+1) := by
  unfold c627H
  exact c627_sum_shift _ _ _ _ (c627_summable q hq m p r)
    (c627_summable q hq (m+1) p r)
    (by simp [c627Term,c627P,Upstream.finiteQPoch_zero])
    (c627_term_m q hq m p r)

private lemma c627_Hp (q : ℂ) (hq : ‖q‖ < 1) (m p r : ℕ) :
    c627H q m p r =
      c627H q m (p+1) r+(c627Q q)^(p+1)*c627H q m (p+1) (r+1) := by
  unfold c627H
  rw [← tsum_mul_left,← (c627_summable q hq m (p+1) r).tsum_add
    ((c627_summable q hq m (p+1) (r+1)).mul_left ((c627Q q)^(p+1)))]
  exact tsum_congr (c627_term_p q hq m p r)

private lemma c627_Hodd (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    c627H q m m (m+1) = c627H q (m+1) (m+1) (m+1)+
      ((c627Q q)^(m+1)+(c627Q q)^(2*m+2))*c627H q (m+1) (m+1) (m+2) := by
  have h1 := c627_Hp q hq m m (m+1)
  have h2 := c627_Hm q hq m (m+1) (m+1)
  have h3 := c627_Hm q hq m (m+1) (m+2)
  have h4 := c627_Hp q hq (m+1) (m+1) (m+2)
  have ha : m+(m+1)+1=2*m+2 := by omega
  have hb : m+(m+2)+1=2*m+3 := by omega
  rw [ha] at h2
  rw [hb] at h3
  have he : 2*m+2=(m+1)+(m+1) := by omega
  have hf : 2*m+3=(m+1)+(m+2) := by omega
  simp only [he,hf,pow_add (c627Q q) (m+1) (m+1),
    pow_add (c627Q q) (m+1) (m+2)] at h2 h3 ⊢
  linear_combination h1+h2+(c627Q q)^(m+1)*h3-
    ((c627Q q)^(m+1)*(c627Q q)^(m+1))*h4

private def c627F (q : ℂ) (n : ℕ) : ℂ :=
  c627H q (n/2) (n/2) ((n+1)/2)

private abbrev c627u (q : ℂ) (n : ℕ) : ℂ := q^n+q^(2*n)

private lemma c627_rec (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c627F q n=c627F q (n+1)+c627u q (n+1)*c627F q (n+2) := by
  by_cases h : n%2=0
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m := ⟨n/2,by omega⟩
    have h0 : (2*m)/2=m := by omega
    have h1 : (2*m+1)/2=m := by omega
    have h2 : (2*m+2)/2=m+1 := by omega
    have h3 : (2*m+3)/2=m+1 := by omega
    have hp : q*(c627Q q)^m=q^(2*m+1) := by
      change q*(q^2)^m=_
      rw [← pow_mul,pow_succ']
    have hu : q*(c627Q q)^m*(1+q*(c627Q q)^m)=c627u q (2*m+1) := by
      rw [hp]
      change q^(2*m+1)*(1+q^(2*m+1))=q^(2*m+1)+q^(2*(2*m+1))
      rw [show 2*(2*m+1)=(2*m+1)*2 by omega,pow_mul]
      ring
    simpa only [c627F,h0,h1,h2,h3,hu] using c627_Hr q hq m m m
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n=2*m+1 := ⟨n/2,by omega⟩
    have h1 : (2*m+1)/2=m := by omega
    have h2 : (2*m+2)/2=m+1 := by omega
    have h3 : (2*m+3)/2=m+1 := by omega
    have h4 : (2*m+4)/2=m+2 := by omega
    have hp : (c627Q q)^(m+1)=q^(2*m+2) := by
      change (q^2)^(m+1)=_
      rw [← pow_mul]
      congr 1
    have hp' : (c627Q q)^(2*m+2)=q^(2*(2*m+2)) := by
      change (q^2)^(2*m+2)=_
      rw [← pow_mul]
    have hu : (c627Q q)^(m+1)+(c627Q q)^(2*m+2)=c627u q (2*m+2) := by
      change (c627Q q)^(m+1)+(c627Q q)^(2*m+2)=q^(2*m+2)+q^(2*(2*m+2))
      rw [hp,hp']
    simpa only [c627F,h1,h2,h3,h4,hu] using c627_Hodd q hq m

private lemma c627_Flim (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (c627F q) atTop (𝓝 1) := by
  obtain ⟨C,K,hC0,hK0,hC,hK⟩ := c627_bounds q hq
  have hpoint (k : ℕ) :
      Tendsto (fun n : ℕ => c627Term q (n/2) (n/2) ((n+1)/2) k)
        atTop (𝓝 (if k=0 then 1 else 0)) := by
    by_cases hk : k=0
    · subst k
      have hi : Tendsto (fun n : ℕ => n/2) atTop atTop :=
        tendsto_atTop_atTop.2 fun B => ⟨2*B,fun n hn => by omega⟩
      have hw : Tendsto (fun n : ℕ => c627W q (n/2)) atTop (𝓝 1) :=
        (c627_Wlim q hq).comp hi
      simpa [c627Term,c627P,Upstream.finiteQPoch_zero] using hw
    · rw [if_neg hk]
      have hi : Tendsto (fun n : ℕ => ((n+1)/2)*k) atTop atTop := by
        refine tendsto_atTop_atTop.2 fun B => ⟨2*B,fun n hn => ?_⟩
        have hnk := Nat.mul_le_mul_left ((n+1)/2) (show 1≤k by omega)
        rw [mul_one] at hnk
        omega
      have hp : Tendsto (fun n : ℕ => (c627Q q)^(((n+1)/2)*k)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (c627_Qdisk q hq)).comp hi
      have hmajor : Tendsto (fun n : ℕ =>
          ((C*K)*((2:ℝ)^k*‖q^(k^2)‖))*‖(c627Q q)^(((n+1)/2)*k)‖) atTop (𝓝 0) := by
        simpa only [norm_zero,mul_zero] using
          hp.norm.const_mul ((C*K)*((2:ℝ)^k*‖q^(k^2)‖))
      exact squeeze_zero_norm
        (fun n => c627_bound_term q hq C K hC0 hK0 hC hK
          (n/2) (n/2) ((n+1)/2) k) hmajor
  have ht := tendsto_tsum_of_dominated_convergence (c627_major q hq C K)
    hpoint (Eventually.of_forall fun n k =>
      c627_major_le q hq C K hC0 hK0 hC hK (n/2) (n/2) ((n+1)/2) k)
  have hz : (∑' k : ℕ, if k=0 then (1:ℂ) else 0)=1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [hk]
  rw [hz] at ht
  change Tendsto (fun n : ℕ => ∑' k : ℕ,
    c627Term q (n/2) (n/2) ((n+1)/2) k) atTop (𝓝 1)
  exact ht

private lemma c627_usum (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖c627u q (n+1)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  intro n
  have h1 : ‖q‖^(n+1)≤‖q‖^n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  have h2 : ‖q‖^(2*(n+1))≤‖q‖^n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  calc
    _ ≤ ‖q^(n+1)‖+‖q^(2*(n+1))‖ := norm_add_le _ _
    _ = ‖q‖^(n+1)+‖q‖^(2*(n+1)) := by rw [norm_pow,norm_pow]
    _ ≤ _ := by linarith

-- Bounded continuants and their exact tail invariant.
private abbrev c627C (u : ℕ → ℂ) (n : ℕ) :=
  ch6Continuants u (fun _ => 1) n

private lemma c627_bound (u : ℕ → ℂ)
    (hs : Summable (fun n : ℕ => ‖u (n+1)‖)) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖(c627C u n).1.1‖ ≤ C ∧ ‖(c627C u n).1.2‖ ≤ C ∧
      ‖(c627C u n).2.1‖ ≤ C ∧ ‖(c627C u n).2.2‖ ≤ C := by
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
      ‖(c627C u n).1.1‖ ≤ D n ∧ ‖(c627C u n).1.2‖ ≤ D n ∧
      ‖(c627C u n).2.1‖ ≤ D n ∧ ‖(c627C u n).2.2‖ ≤ D n := by
    induction n with
    | zero => simp [c627C,ch6Continuants,D]
    | succ n ih =>
      obtain ⟨h1,h2,h3,h4⟩ := ih
      change ‖(c627C u n).1.2‖ ≤ D (n+1) ∧
        ‖1*(c627C u n).1.2+u (n+1)*(c627C u n).1.1‖ ≤ D (n+1) ∧
        ‖(c627C u n).2.2‖ ≤ D (n+1) ∧
        ‖1*(c627C u n).2.2+u (n+1)*(c627C u n).2.1‖ ≤ D (n+1)
      simp only [one_mul]
      exact ⟨h2.trans (hmono n),hstep n _ _ h1 h2,
        h4.trans (hmono n),hstep n _ _ h3 h4⟩
  refine ⟨C,fun n => ?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := hfinite n
  exact ⟨h1.trans (hDle n),h2.trans (hDle n),
    h3.trans (hDle n),h4.trans (hDle n)⟩

private lemma c627_invariant (u F : ℕ → ℂ)
    (hF : ∀ n : ℕ, F n=F (n+1)+u (n+1)*F (n+2)) (n : ℕ) :
    (c627C u n).1.2*F (n+1)+(c627C u n).1.1*(u (n+1)*F (n+2))=F 0 ∧
    (c627C u n).2.2*F (n+1)+(c627C u n).2.1*(u (n+1)*F (n+2))=F 1 := by
  induction n with
  | zero =>
    constructor
    · simpa [c627C,ch6Continuants] using (hF 0).symm
    · simp [c627C,ch6Continuants]
  | succ n ih =>
    change ((1*(c627C u n).1.2+u (n+1)*(c627C u n).1.1)*F (n+2)+
        (c627C u n).1.2*(u (n+2)*F (n+3))=F 0) ∧
      ((1*(c627C u n).2.2+u (n+1)*(c627C u n).2.1)*F (n+2)+
        (c627C u n).2.2*(u (n+2)*F (n+3))=F 1)
    constructor
    · linear_combination ih.1 - (c627C u n).1.2*hF (n+1)
    · linear_combination ih.2 - (c627C u n).2.2*hF (n+1)

private lemma c627_mul_zero (X Y : ℕ → ℂ) (C : ℝ)
    (hX : ∀ n, ‖X n‖≤C) (hY : Tendsto Y atTop (nhds 0)) :
    Tendsto (fun n => X n*Y n) atTop (nhds 0) := by
  apply squeeze_zero_norm (a := fun n => C*‖Y n‖)
  · intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hX n) (norm_nonneg _)
  · have h := hY.norm
    simpa only [norm_zero,mul_zero] using h.const_mul C

private lemma c627_column_limit (u F X Y : ℕ → ℂ) (v : ℂ) (C : ℝ)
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
  have h1 := c627_mul_zero X (fun n => 1-F (n+1)) C hX hdiff
  have h2 := c627_mul_zero Y (fun n => u (n+1)*F (n+2)) C hY hprod
  have hz : Tendsto (fun n => X n-v) atTop (nhds 0) := by
    apply (show Tendsto (fun n => X n*(1-F (n+1))-Y n*(u (n+1)*F (n+2)))
        atTop (nhds 0) by simpa using h1.sub h2).congr'
    exact Eventually.of_forall fun n => by rw [← hinv n]; ring
  simpa only [sub_add_cancel,zero_add] using hz.add_const v

-- Identify the two initial tails using the already proved Watson endpoints.
private lemma c627_sign (q : ℂ) (r k : ℕ) :
    (-1:ℂ)^k*(-q)^(k^2+2*r*k)=q^(k^2+2*r*k) := by
  have ht := Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  have he : k^2+2*r*k=k+2*(Nat.choose k 2+r*k) := by
    rw [← ht]
    ring
  have hs : (-1:ℂ)^k*(-q)^k=q^k := by
    rw [← mul_pow]
    simp
  rw [he,pow_add (-q) k (2*(Nat.choose k 2+r*k)),pow_mul (-q) 2,
    show (-q)^2=q^2 by ring,pow_add q k (2*(Nat.choose k 2+r*k)),pow_mul q 2,
    ← mul_assoc,hs]

private lemma c627_initial_term (q : ℂ) (hq : ‖q‖ < 1) (r k : ℕ) :
    c627Term q 0 0 r k =
      c627W q 0 * ((-1:ℂ)^k*Upstream.finiteQPoch (-q) (q^2) k*
        (-q)^(k^2+2*r*k)/Upstream.finiteQPoch (q^4) (q^4) k) := by
  have hQ := c627_Qdisk q hq
  have hw : c627W q 0=Upstream.finiteQPoch (-c627Q q) (c627Q q) k*c627W q k := by
    unfold c627W
    rw [pow_zero,mul_one]
    exact qPochhammerInfinity_eq_finite_mul_shift (-c627Q q) (c627Q q) hQ k
  have hd : c627D q k*Upstream.finiteQPoch (-c627Q q) (c627Q q) k=
      Upstream.finiteQPoch (q^4) (q^4) k := by
    calc
      _ = Upstream.finiteQPoch ((c627Q q)^2) ((c627Q q)^2) k :=
        finiteQPoch_mul_neg (c627Q q) (c627Q q) k
      _ = _ := congrArg (fun z : ℂ => Upstream.finiteQPoch z z k)
        (show (c627Q q)^2=q^4 by change (q^2)^2=q^4; ring)
  have hD := c627_Dne q hq k
  have hB : Upstream.finiteQPoch (-c627Q q) (c627Q q) k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-c627Q q) (c627Q q)
      (by simpa only [norm_neg] using hQ) hQ k
  have hp : q^(k^2+2*r*k)=q^(k^2)*(c627Q q)^(r*k) := by
    rw [show 2*r*k=2*(r*k) by ring,pow_add,pow_mul q 2 (r*k)]
  have hs : (-1:ℂ)^k*Upstream.finiteQPoch (-q) (q^2) k*(-q)^(k^2+2*r*k)=
      Upstream.finiteQPoch (-q) (q^2) k*q^(k^2+2*r*k) := by
    calc
      _ = Upstream.finiteQPoch (-q) (q^2) k*((-1:ℂ)^k*(-q)^(k^2+2*r*k)) := by ring
      _ = _ := by rw [c627_sign]
  unfold c627Term c627P
  simp only [pow_zero,mul_one,Nat.zero_add]
  rw [hs,hp,hw,← hd]
  field_simp [hD,hB] <;> ring

private lemma c627_F0 (q : ℂ) (hq : ‖q‖ < 1) :
    c627F q 0=c627W q 0*Chapter04.Entry_4_2_7.rightSeries (-q) := by
  change c627H q 0 0 0=_
  unfold c627H Chapter04.Entry_4_2_7.rightSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Chapter04.Entry_4_2_7.rightTerm,show (-q)^2=q^2 by ring,show (-q)^4=q^4 by ring]
  simpa only [mul_zero,zero_mul,add_zero] using c627_initial_term q hq 0 k

private lemma c627_F1 (q : ℂ) (hq : ‖q‖ < 1) :
    c627F q 1=c627W q 0*Chapter04.Entry_4_2_11.rightSeries (-q) := by
  change c627H q 0 0 1=_
  unfold c627H Chapter04.Entry_4_2_11.rightSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Chapter04.Entry_4_2_11.rightTerm,show (-q)^2=q^2 by ring,
    show (-q)^4=q^4 by ring,show k*(k+2)=k^2+2*1*k by ring]
  exact c627_initial_term q hq 1 k

private lemma c627_Wne (q : ℂ) (hq : ‖q‖ < 1) : c627W q 0≠0 := by
  unfold c627W
  rw [pow_zero,mul_one]
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one (-c627Q q) (c627Q q)
    (by simpa only [norm_neg] using c627_Qdisk q hq) (c627_Qdisk q hq)

private lemma c627_phi_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q≠0) :
    Chapter03.Entry_3_6_4.phi ((-q)^3)=
      qPochhammerInfinity (q^3) (q^6)^2*qPochhammerInfinity (q^6) (q^6) := by
  unfold Chapter03.Entry_3_6_4.phi
  have hbase : (-q)^3*(-q)^3=q^6 := by ring
  have hd : ‖(-q)^3*(-q)^3‖<1 := by
    rw [hbase]
    exact c627_disk q hq 6 (by decide)
  rw [ramanujanTheta_eq_thetaProduct _ _ (pow_ne_zero _ (neg_ne_zero.mpr hq0))
    (pow_ne_zero _ (neg_ne_zero.mpr hq0)) hd]
  unfold ramanujanThetaProduct
  rw [hbase,show -((-q)^3)=q^3 by ring]
  ring

private lemma c627_theta_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q≠0) :
    ramanujanTheta (-q) ((-q)^5)=
      qPochhammerInfinity q (q^6)*qPochhammerInfinity (q^5) (q^6)*
        qPochhammerInfinity (q^6) (q^6) := by
  have hbase : (-q)*(-q)^5=q^6 := by ring
  have hd : ‖(-q)*(-q)^5‖<1 := by
    rw [hbase]
    exact c627_disk q hq 6 (by decide)
  rw [ramanujanTheta_eq_thetaProduct _ _ (neg_ne_zero.mpr hq0)
    (pow_ne_zero _ (neg_ne_zero.mpr hq0)) hd]
  unfold ramanujanThetaProduct
  rw [hbase,neg_neg,show -((-q)^5)=q^5 by ring]

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII
open Filter
open scoped BigOperators Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ch6HasCF true 1 ((fun n => q ^ n + q ^ (2 * n))) (fun _ => 1)
      (qPochInf q (q ^ 6) * qPochInf (q ^ 5) (q ^ 6) / qPochInf (q ^ 3) (q ^ 6) ^ 2) := by
  by_cases hq0 : q=0
  · subst q
    have hu (n : ℕ) : c627u 0 (n+1)=0 := by
      change (0:ℂ)^(n+1)+0^(2*(n+1))=0
      simp [zero_pow (show n+1≠0 by omega),zero_pow (show 2*(n+1)≠0 by omega)]
    have hc (n : ℕ) : (c627C (c627u 0) n).1.2=1 ∧ (c627C (c627u 0) n).2.2=1 := by
      induction n with
      | zero => simp [c627C,ch6Continuants]
      | succ n ih =>
        change (1*(c627C (c627u 0) n).1.2+c627u 0 (n+1)*(c627C (c627u 0) n).1.1=1) ∧
          (1*(c627C (c627u 0) n).2.2+c627u 0 (n+1)*(c627C (c627u 0) n).2.1=1)
        simp [hu,ih.1,ih.2]
    unfold ch6HasCF
    simp only [if_true,one_mul]
    constructor
    · exact Eventually.of_forall fun n => by
        change (c627C (c627u 0) n).1.2≠0
        rw [(hc n).1]
        exact one_ne_zero
    · have he : (fun n : ℕ => (c627C (c627u 0) n).2.2/(c627C (c627u 0) n).1.2)=
          fun _ => (1:ℂ) := by
        funext n
        rw [(hc n).1,(hc n).2]
        simp
      change Tendsto (fun n : ℕ => (c627C (c627u 0) n).2.2/(c627C (c627u 0) n).1.2) atTop _
      rw [he]
      simpa [qPochInf] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1:ℂ)) atTop (nhds 1))
  · let u := c627u q
    let F := c627F q
    have hu : Summable (fun n : ℕ => ‖u (n+1)‖) := c627_usum q hq
    have hF : Tendsto F atTop (nhds 1) := c627_Flim q hq
    have hrec : ∀ n : ℕ, F n=F (n+1)+u (n+1)*F (n+2) := c627_rec q hq
    obtain ⟨C,hC⟩ := c627_bound u hu
    have hA := c627_column_limit u F
      (fun n => (c627C u n).1.2) (fun n => (c627C u n).1.1) (F 0) C
      hu hF (fun n => (hC n).2.1) (fun n => (hC n).1)
      (fun n => (c627_invariant u F hrec n).1)
    have hB := c627_column_limit u F
      (fun n => (c627C u n).2.2) (fun n => (c627C u n).2.1) (F 1) C
      hu hF (fun n => (hC n).2.2.2) (fun n => (hC n).2.2.1)
      (fun n => (c627_invariant u F hrec n).2)
    have hminus : ‖-q‖<1 := by simpa only [norm_neg] using hq
    have hpsi := Chapter04.Entry_4_2_7.psi_ne_zero (-q) hminus
    have h7 := Chapter04.Entry_4_2_7.identity (-q) hminus
    have h11 := Chapter04.Entry_4_2_11.identity (-q) hminus
    unfold Chapter04.Entry_4_2_7.statement at h7
    unfold Chapter04.Entry_4_2_11.statement at h11
    have h0 : F 0=c627W q 0*
        (qPochhammerInfinity (q^3) (q^6)^2*qPochhammerInfinity (q^6) (q^6)/
          Chapter01.Entry_1_6_6.psi (-q)) := by
      change c627F q 0=_
      rw [c627_F0 q hq,← h7,c627_phi_product q hq hq0]
    have h1 : F 1=c627W q 0*
        (qPochhammerInfinity q (q^6)*qPochhammerInfinity (q^5) (q^6)*
          qPochhammerInfinity (q^6) (q^6)/Chapter01.Entry_1_6_6.psi (-q)) := by
      change c627F q 1=_
      rw [c627_F1 q hq,← h11,c627_theta_product q hq hq0]
    have hW := c627_Wne q hq
    have h6 := c627_disk q hq 6 (by decide)
    have hP3 := qPochhammerInfinity_ne_zero_of_norm_lt_one (q^3) (q^6)
      (c627_disk q hq 3 (by decide)) h6
    have hP6 := eulerPochhammerInfinity_ne_zero (q^6) h6
    have hne : F 0≠0 := by
      rw [h0]
      exact mul_ne_zero hW (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hP3) hP6) hpsi)
    have hratio : F 1/F 0 =
        qPochInf q (q^6)*qPochInf (q^5) (q^6)/qPochInf (q^3) (q^6)^2 := by
      rw [h0,h1]
      change (c627W q 0*
        (qPochhammerInfinity q (q^6)*qPochhammerInfinity (q^5) (q^6)*
          qPochhammerInfinity (q^6) (q^6)/Chapter01.Entry_1_6_6.psi (-q)))/
        (c627W q 0*
          (qPochhammerInfinity (q^3) (q^6)^2*qPochhammerInfinity (q^6) (q^6)/
            Chapter01.Entry_1_6_6.psi (-q)))=
        qPochhammerInfinity q (q^6)*qPochhammerInfinity (q^5) (q^6)/
          qPochhammerInfinity (q^3) (q^6)^2
      field_simp [hW,hpsi,hP3,hP6] <;> ring
    unfold ch6HasCF
    simp only [if_true,one_mul]
    constructor
    · exact hA.eventually_ne hne
    · rw [← hratio]
      exact hB.div hA hne
