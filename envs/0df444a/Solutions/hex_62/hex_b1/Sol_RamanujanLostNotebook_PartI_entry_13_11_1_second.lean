-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_13_11_1_second
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:58:42.716531+00:00
-- url     : https://prove2.me/submissions/b99a8b59-1938-45af-ad50-4d5db4f95ec2

import Definitions.hex_8e.hex_bd.Def_RamanujanLostNotebook_PartI_ch13_ch13Correction
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
import Definitions.hex_53.hex_7c.Def_RamanujanLostNotebook_PartI_ch13_ch13RamY1
import Definitions.hex_95.hex_af.Def_RamanujanLostNotebook_PartI_ch13_ch13RamY2
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_d8.hex_51.Def_RamanujanLostNotebook_PartI_ch13_ch13S
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_11_1_second`

Title: Precision after the second correction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.11.1, p. 307, unnumbered congruence after (13.11.12).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter Asymptotics
open scoped BigOperators Topology

noncomputable section

-- The two central terms are normalized using x = -a q^(2N-1);
-- the correction appearing in the statement is y = x⁻¹-1.
private def c1311w (q : ℝ) (j : ℕ) : ℝ :=
  (-1)^j*q^(j*(j+1))

private def c1311p (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => c1311p x j+x^(j+1)+(x⁻¹)^(j+1)

private def c1311D (q x : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, c1311w q j*c1311p x j

private def c1311T (q : ℝ) (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, c1311w q (N+k)*f (N+k)

private def c1311F (q x : ℝ) (N : ℕ) : ℝ :=
  (x⁻¹-1)*c1311D q x N-c1311T q N (fun j => x^j)

private def c1311S (q : ℝ) : ℝ :=
  c1311T q 0 (fun j => 2*(j:ℝ)+1)

private def c1311U (q : ℝ) (N : ℕ) : ℝ :=
  c1311T q N (fun j => (j:ℝ)+1)

private def c1311C (N : ℕ) : ℝ := 2*8^N

private def c1311B (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (2*((j+1:ℕ):ℝ)+1)

private def c1311E (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (32:ℝ)^j

private lemma c1311_w_norm (q : ℝ) (hq : 0≤q) (j : ℕ) :
    ‖c1311w q j‖=q^(j*(j+1)) := by
  simp [c1311w,Real.norm_eq_abs,abs_of_nonneg hq]

private lemma c1311_p_one (j : ℕ) : c1311p 1 j=2*(j:ℝ)+1 := by
  induction j with
  | zero => norm_num [c1311p]
  | succ j ih =>
    simp only [c1311p,ih,inv_one,one_pow,Nat.cast_succ]
    ring

private lemma c1311_pair (x : ℝ) (hx : x≠0) (j : ℕ) :
    (1-x)*c1311p x j=(x⁻¹)^j-x^(j+1) := by
  induction j with
  | zero => simp [c1311p]
  | succ j ih =>
    have hi : x*(x⁻¹)^(j+1)=(x⁻¹)^j := by
      rw [pow_succ',← mul_assoc,mul_inv_cancel₀ hx,one_mul]
    simp only [c1311p,mul_add,ih]
    rw [pow_succ x (j+1)]
    linear_combination -hi

private lemma c1311_p_bound (x R : ℝ) (hR : 1≤R)
    (hx : ‖x‖≤R) (hi : ‖x⁻¹‖≤R) (j : ℕ) :
    ‖c1311p x j‖≤(2*(j:ℝ)+1)*R^j := by
  induction j with
  | zero => norm_num [c1311p]
  | succ j ih =>
    have h0 : 0≤R := by linarith
    have hr : R^j≤R^(j+1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg h0 j) hR
    have h1 : ‖x^(j+1)‖≤R^(j+1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    have h2 : ‖(x⁻¹)^(j+1)‖≤R^(j+1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hi _
    calc
      _ ≤ ‖c1311p x j‖+‖x^(j+1)‖+‖(x⁻¹)^(j+1)‖ := by
        rw [c1311p]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (2*(j:ℝ)+1)*R^j+R^(j+1)+R^(j+1) :=
        add_le_add (add_le_add ih h1) h2
      _ ≤ (2*(j:ℝ)+1)*R^(j+1)+R^(j+1)+R^(j+1) := by
        gcongr
      _ = _ := by push_cast; ring

private lemma c1311_inv_le (q x : ℝ) (hq : 0<q) (hx : q≤x) :
    x⁻¹≤q⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le hq hx

private lemma c1311_p_weight (q x : ℝ) (hq : 0<q) (hq1 : q≤1)
    (hx : q≤x) (hx' : x≤q⁻¹) (j : ℕ) :
    ‖c1311w q j*c1311p x j‖≤(2*(j:ℝ)+1)*q^(j*j) := by
  have hx0 : 0<x := hq.trans_le hx
  have hi0 : 1≤q⁻¹ := by
    simpa only [inv_one] using c1311_inv_le q 1 hq hq1
  have hb := c1311_p_bound x q⁻¹ hi0
    (by simpa only [Real.norm_eq_abs,abs_of_pos hx0] using hx')
    (by simpa only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx0)] using
      c1311_inv_le q x hq hx) j
  rw [norm_mul,c1311_w_norm q hq.le]
  calc
    _ ≤ q^(j*(j+1))*((2*(j:ℝ)+1)*(q⁻¹)^j) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hq.le _)
    _ = _ := by
      rw [show j*(j+1)=j*j+j by ring,pow_add,inv_pow]
      have h : q^j*(q^j)⁻¹=1 := mul_inv_cancel₀ (pow_ne_zero _ hq.ne')
      calc
        _ = (2*(j:ℝ)+1)*q^(j*j)*(q^j*(q^j)⁻¹) := by ring
        _ = _ := by rw [h,mul_one]

private lemma c1311_D_bound (q x : ℝ) (hq : 0<q) (hq1 : q≤1)
    (hx : q≤x) (hx' : x≤q⁻¹) (m : ℕ) :
    ‖c1311D q x (m+1)-1‖≤q*c1311B m := by
  induction m with
  | zero => simp [c1311D,c1311w,c1311p,c1311B]
  | succ m ih =>
    have he : c1311D q x (m+1+1)-1 =
        (c1311D q x (m+1)-1)+c1311w q (m+1)*c1311p x (m+1) := by
      simp only [c1311D,Finset.sum_range_succ]
      ring
    rw [he]
    calc
      _ ≤ ‖c1311D q x (m+1)-1‖+‖c1311w q (m+1)*c1311p x (m+1)‖ :=
        norm_add_le _ _
      _ ≤ q*c1311B m+(2*((m+1:ℕ):ℝ)+1)*q^((m+1)*(m+1)) :=
        add_le_add ih (c1311_p_weight q x hq hq1 hx hx' (m+1))
      _ ≤ q*c1311B m+(2*((m+1:ℕ):ℝ)+1)*q := by
        gcongr
        simpa only [pow_one] using
          pow_le_pow_of_le_one hq.le hq1
            (show 1 ≤ (m+1)*(m+1) by nlinarith [Nat.zero_le m])
      _ = _ := by simp only [c1311B,Finset.sum_range_succ]; ring

private lemma c1311_D_pos (q x : ℝ) (hq : 0<q) (hq1 : q≤1)
    (hx : q≤x) (hx' : x≤q⁻¹) (m : ℕ) (hb : q*c1311B m<1/2) :
    1/2<c1311D q x (m+1) := by
  have h := c1311_D_bound q x hq hq1 hx hx' m
  rw [Real.norm_eq_abs,abs_le] at h
  linarith [h.1]

-- A geometric comparison that includes the estimate of the actual tsum.
private lemma c1311_geometric {f : ℕ → ℝ} (B r : ℝ)
    (hr : 0≤r) (hr' : r<1)
    (hb : ∀ k, ‖f k‖≤B*r^k) :
    Summable f ∧ ‖∑' k : ℕ, f k‖≤B/(1-r) := by
  have hg := (summable_geometric_of_lt_one hr hr').mul_left B
  have hs : Summable (fun k => ‖f k‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hs.of_norm,?_⟩
  calc
    _ ≤ ∑' k : ℕ, ‖f k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, B*r^k := hs.tsum_le_tsum hb hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr']; ring

private lemma c1311_w_power_bound (q x : ℝ) (hq : 0<q) (hq1 : q≤1)
    (hx : 0≤x) (hx' : x≤q⁻¹) (j : ℕ) :
    ‖c1311w q j*x^j‖≤q^j := by
  rw [norm_mul,c1311_w_norm q hq.le,norm_pow,Real.norm_eq_abs,abs_of_nonneg hx]
  have h := pow_le_pow_left₀ hx hx' j
  calc
    _ ≤ q^(j*(j+1))*(q⁻¹)^j :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hq.le _)
    _ = q^(j*j) := by
      rw [show j*(j+1)=j*j+j by ring,pow_add,inv_pow,mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hq.ne'),mul_one]
    _ ≤ _ := by
      apply pow_le_pow_of_le_one hq.le hq1
      cases j with
      | zero => simp
      | succ j => nlinarith [Nat.zero_le j]

private lemma c1311_global_tail (q x : ℝ) (hq : 0<q) (hq1 : q<1)
    (hx : 0≤x) (hx' : x≤q⁻¹) (N : ℕ) :
    Summable (fun k : ℕ => c1311w q (N+k)*x^(N+k)) ∧
      ‖c1311T q N (fun j => x^j)‖≤q^N/(1-q) := by
  apply c1311_geometric (q^N) q hq.le hq1
  intro k
  rw [← pow_add]
  exact c1311_w_power_bound q x hq hq1.le hx hx' (N+k)

-- For bounded arguments, the quadratic exponent retains q^(N(N+1)).
private lemma c1311_tail_bound (q : ℝ) (hq : 0≤q) (hq1 : q≤1/16)
    (N : ℕ) (f : ℕ → ℝ) (hf : ∀ j, ‖f j‖≤(8:ℝ)^j) :
    Summable (fun k : ℕ => c1311w q (N+k)*f (N+k)) ∧
      ‖c1311T q N f‖≤c1311C N*q^(N*(N+1)) := by
  have h (k : ℕ) : ‖c1311w q (N+k)*f (N+k)‖≤
      (q^(N*(N+1))*(8:ℝ)^N)*(1/2:ℝ)^k := by
    rw [norm_mul,c1311_w_norm q hq]
    have he : (N+k)*(N+k+1)=N*(N+1)+k*(2*N+k+1) := by ring
    have hq' : q≤1 := by linarith
    have h1 : q^(k*(2*N+k+1))≤q^k := by
      apply pow_le_pow_of_le_one hq hq'
      nlinarith [Nat.zero_le N,Nat.zero_le k]
    have h2 : q^k≤(1/16:ℝ)^k := pow_le_pow_left₀ hq hq1 k
    calc
      _ ≤ q^((N+k)*(N+k+1))*(8:ℝ)^(N+k) :=
        mul_le_mul_of_nonneg_left (hf _) (pow_nonneg hq _)
      _ = q^(N*(N+1))*q^(k*(2*N+k+1))*((8:ℝ)^N*8^k) := by
        rw [he,pow_add q,pow_add (8:ℝ)]
      _ ≤ q^(N*(N+1))*(1/16:ℝ)^k*((8:ℝ)^N*8^k) := by
        gcongr
        exact h1.trans h2
      _ = _ := by
        rw [show (1/2:ℝ)=(1/16)*8 by norm_num,mul_pow]
        ring
  obtain ⟨hs,hb⟩ := c1311_geometric _ (1/2) (by norm_num) (by norm_num) h
  refine ⟨hs,hb.trans_eq ?_⟩
  unfold c1311C
  ring

private lemma c1311_nat_bound (j : ℕ) : (j:ℝ)+1≤(8:ℝ)^j := by
  have h : j+1≤2^j := Nat.lt_two_pow_self
  calc
    _ = ((j+1:ℕ):ℝ) := by push_cast; ring
    _ ≤ (2:ℝ)^j := by exact_mod_cast h
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) j

private lemma c1311_one_bound (j : ℕ) : ‖(1:ℝ)‖≤(8:ℝ)^j := by
  simpa only [norm_one,one_pow] using
    pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) (show (1:ℝ)≤8 by norm_num) j

private lemma c1311_j_bound (j : ℕ) : ‖(j:ℝ)‖≤(8:ℝ)^j := by
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg j)]
  linarith [c1311_nat_bound j]

private lemma c1311_j1_bound (j : ℕ) : ‖(j:ℝ)+1‖≤(8:ℝ)^j := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact c1311_nat_bound j

private lemma c1311_2j1_bound (j : ℕ) : ‖2*(j:ℝ)+1‖≤(8:ℝ)^j := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ]
    nlinarith [pow_nonneg (show (0:ℝ)≤8 by norm_num) j]

private lemma c1311_power_bound (x : ℝ) (hx : ‖x‖≤2) (j : ℕ) :
    ‖x^j‖≤(8:ℝ)^j := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (by norm_num)) _

-- Exact normalization. We use m=N-1 so no negative natural exponents
-- or subtraction of leading powers is needed.
private def c1311g (q x : ℝ) (m i : ℕ) : ℝ :=
  ((-1)^m*(-1)^i)*
    (q^(m*(m+1))*q^(i*i)/(q^(2*m+1))^i)*
    (x^i*(x⁻¹)^m)

private lemma c1311_q_cancel (q : ℝ) (hq : q≠0) (m i j : ℕ)
    (he : m*(m+1)+i*i=(2*m+1)*i+j*(j+1)) :
    q^(m*(m+1))*q^(i*i)/(q^(2*m+1))^i=q^(j*(j+1)) := by
  rw [← pow_add,← pow_mul,he,pow_add]
  apply (div_eq_iff (pow_ne_zero _ hq)).2
  ring

private lemma c1311_g_lower (q x : ℝ) (hq : q≠0) (hx : x≠0)
    (m j : ℕ) (hj : j ≤ m) :
    c1311g q x m (m-j)=c1311w q j*(x⁻¹)^j := by
  let i := m-j
  have hm : m=i+j := by dsimp [i]; omega
  have he : m*(m+1)+i*i=(2*m+1)*i+j*(j+1) := by rw [hm]; ring
  have hsign : (-1:ℝ)^m*(-1)^i=(-1)^j := by
    rw [hm,pow_add]
    have h : (-1:ℝ)^i*(-1)^i=1 := by rw [← mul_pow]; norm_num
    calc
      _ = ((-1:ℝ)^i*(-1)^i)*(-1)^j := by ring
      _ = _ := by rw [h,one_mul]
  have hpow : x^i*(x⁻¹)^m=(x⁻¹)^j := by
    rw [hm,pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ hx,one_pow,one_mul]
  change c1311g q x m i=_
  rw [c1311g,c1311_q_cancel q hq m i j he,hsign,hpow,c1311w]

private lemma c1311_g_upper (q x : ℝ) (hq : q≠0) (hx : x≠0)
    (m j : ℕ) :
    c1311g q x m (m+1+j)= -x*(c1311w q j*x^j) := by
  have he : m*(m+1)+(m+1+j)*(m+1+j)=
      (2*m+1)*(m+1+j)+j*(j+1) := by ring
  have hsign : (-1:ℝ)^m*(-1)^(m+1+j)= -((-1)^j) := by
    rw [pow_add (-1:ℝ) (m+1) j,pow_succ (-1:ℝ) m]
    have h : (-1:ℝ)^m*(-1)^m=1 := by rw [← mul_pow]; norm_num
    calc
      _ = ((-1:ℝ)^m*(-1)^m)*(-1)*(-1)^j := by ring
      _ = _ := by rw [h,one_mul,neg_one_mul]
  have hpow : x^(m+1+j)*(x⁻¹)^m=x^(j+1) := by
    rw [show m+1+j=(j+1)+m by omega,pow_add,mul_assoc,← mul_pow,
      mul_inv_cancel₀ hx,one_pow,mul_one]
  rw [c1311g,c1311_q_cancel q hq m (m+1+j) j he,hsign,hpow,c1311w,pow_succ]
  ring

private lemma c1311_normalized (q x : ℝ) (hq : 0<q) (hq1 : q<1)
    (hx : q≤x) (hx' : x≤q⁻¹) (m : ℕ) :
    (∑' i : ℕ, c1311g q x m i)=x*c1311F q x (m+1) := by
  have hx0 : 0<x := hq.trans_le hx
  have hu := (c1311_global_tail q x hq hq1 hx0.le hx' 0).1
  have hgTail : Summable (fun j : ℕ => c1311g q x m (j+(m+1))) := by
    apply (hu.mul_left (-x)).congr
    intro j
    simpa only [Nat.zero_add,add_comm j (m+1)] using
      (c1311_g_upper q x hq.ne' hx0.ne' m j).symm
  have hg : Summable (c1311g q x m) := (summable_nat_add_iff (m+1)).1 hgTail
  have hu' : Summable (fun j : ℕ => c1311w q j*x^j) := by
    simpa only [Nat.zero_add] using hu
  have hhead : (∑ i ∈ Finset.range (m+1), c1311g q x m i)=
      ∑ j ∈ Finset.range (m+1), c1311w q j*(x⁻¹)^j := by
    rw [← Finset.sum_range_reflect (c1311g q x m) (m+1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ m := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
    rw [show m+1-1=m by omega]
    exact c1311_g_lower q x hq.ne' hx0.ne' m j hj'
  have htail : (∑' j : ℕ, c1311g q x m (j+(m+1)))=
      -x*(∑' j : ℕ, c1311w q j*x^j) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [add_comm j (m+1),c1311_g_upper q x hq.ne' hx0.ne']
  have hsplit : (∑' j : ℕ, c1311w q j*x^j)=
      (∑ j ∈ Finset.range (m+1), c1311w q j*x^j)+c1311T q (m+1) (fun j=>x^j) := by
    simpa only [c1311T,add_comm] using (hu'.sum_add_tsum_nat_add (m+1)).symm
  have hpair : (∑ j ∈ Finset.range (m+1), c1311w q j*(x⁻¹)^j)-
      x*(∑ j ∈ Finset.range (m+1), c1311w q j*x^j)=(1-x)*c1311D q x (m+1) := by
    rw [c1311D,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hp := c1311_pair x hx0.ne' j
    rw [pow_succ] at hp
    linear_combination -(c1311w q j)*hp
  rw [← hg.sum_add_tsum_nat_add (m+1),hhead,htail,hsplit]
  have hinv : x*(x⁻¹-1)=1-x := by rw [mul_sub,mul_inv_cancel₀ hx0.ne',mul_one]
  unfold c1311F
  calc
    _ = ((∑ j ∈ Finset.range (m+1), c1311w q j*(x⁻¹)^j)-
        x*(∑ j ∈ Finset.range (m+1), c1311w q j*x^j))-
        x*c1311T q (m+1) (fun j=>x^j) := by ring
    _ = _ := by rw [hpair,← hinv]; ring

private lemma c1311_root_iff (q x : ℝ) (hq : 0<q) (hq1 : q<1)
    (hx : q≤x) (hx' : x≤q⁻¹) (m : ℕ) :
    ch13Partial (q:ℂ) ((-x/q^(2*m+1):ℝ):ℂ)=0 ↔ c1311F q x (m+1)=0 := by
  let a : ℝ := -x/q^(2*m+1)
  let c : ℝ := (-1)^m*q^(m*(m+1))*(x⁻¹)^m
  have hx0 : 0<x := hq.trans_le hx
  have hc : c≠0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ hq.ne')) (pow_ne_zero _ (inv_ne_zero hx0.ne'))
  have hg (i : ℕ) : c1311g q x m i=c*(a^i*q^(i*i)) := by
    unfold c1311g
    dsimp [c,a]
    rw [div_pow,show (-x)^i=(-1:ℝ)^i*x^i by rw [← neg_one_mul x,mul_pow]]
    simp only [div_eq_mul_inv]
    ring
  have hs : c*(∑' i : ℕ, a^i*q^(i*i))=x*c1311F q x (m+1) := by
    rw [← tsum_mul_left]
    simp_rw [← hg]
    exact c1311_normalized q x hq hq1 hx hx' m
  have hcast : ch13Partial (q:ℂ) (a:ℂ)=(((∑' i : ℕ, a^i*q^(i*i)):ℝ):ℂ) := by
    rw [ch13Partial,Complex.ofReal_tsum]
    apply tsum_congr
    intro i
    push_cast
    rfl
  change ch13Partial (q:ℂ) (a:ℂ)=0 ↔ _
  rw [hcast]
  constructor
  · intro hz
    have hz' : (∑' i : ℕ, a^i*q^(i*i))=0 := by exact_mod_cast hz
    rw [hz',mul_zero] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left hx0.ne'
  · intro hz
    rw [hz,mul_zero] at hs
    have hz' := (mul_eq_zero.mp hs).resolve_left hc
    exact_mod_cast hz'

-- Continuity needed for the intermediate-value argument is local in x.
private lemma c1311_F_cont (q : ℝ) (hq : 0≤q) (hq1 : q≤1/16) (N : ℕ) :
    ContinuousOn (fun x : ℝ => c1311F q x N) (Set.Icc (1/2) 2) := by
  have hp (j : ℕ) : ContinuousOn (fun x : ℝ => c1311p x j) (Set.Icc (1/2) 2) := by
    induction j with
    | zero => exact continuousOn_const
    | succ j ih =>
      have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc (1/2) 2) :=
        continuousOn_id.inv₀ (fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1))
      refine ((ih.add (continuousOn_id.pow (j+1))).add (hi.pow (j+1))).congr ?_
      intro z hz
      simp [c1311p]
  have hD : ContinuousOn (fun x : ℝ => c1311D q x N) (Set.Icc (1/2) 2) := by
    unfold c1311D
    exact continuousOn_finsetSum _ (fun j hj => continuousOn_const.mul (hp j))
  have hT : ContinuousOn (fun x : ℝ => c1311T q N (fun j=>x^j)) (Set.Icc (1/2) 2) := by
    intro x hx
    have hbound (z : ℝ) (hz : z∈Set.Icc (1/2:ℝ) 2) (k : ℕ) :
        ‖c1311w q (N+k)*z^(N+k)‖≤(q^(N*(N+1))*(8:ℝ)^N)*(1/2:ℝ)^k := by
      have hz0 : 0≤z := by linarith [hz.1]
      have hz8 : z≤8 := by linarith [hz.2]
      rw [norm_mul,c1311_w_norm q hq,norm_pow,Real.norm_eq_abs,abs_of_nonneg hz0]
      have hq' : q≤1 := by linarith
      have he : (N+k)*(N+k+1)=N*(N+1)+k*(2*N+k+1) := by ring
      calc
        _ ≤ q^((N+k)*(N+k+1))*(8:ℝ)^(N+k) := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz8 _) (pow_nonneg hq _)
        _ = q^(N*(N+1))*q^(k*(2*N+k+1))*((8:ℝ)^N*8^k) := by
          rw [he,pow_add q,pow_add (8:ℝ)]
        _ ≤ q^(N*(N+1))*(1/16:ℝ)^k*((8:ℝ)^N*8^k) := by
          gcongr
          exact (pow_le_pow_of_le_one hq hq'
            (show k≤k*(2*N+k+1) by nlinarith [Nat.zero_le N,Nat.zero_le k])).trans
              (pow_le_pow_left₀ hq hq1 k)
        _ = _ := by rw [show (1/2:ℝ)=(1/16)*8 by norm_num,mul_pow]; ring
    change Tendsto (fun z : ℝ => ∑' k : ℕ, c1311w q (N+k)*z^(N+k))
      (nhdsWithin x (Set.Icc (1/2) 2))
      (nhds (∑' k : ℕ, c1311w q (N+k)*x^(N+k)))
    apply tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left
        (q^(N*(N+1))*(8:ℝ)^N))
    · intro k
      exact ((continuous_const.mul (continuous_id.pow (N+k))).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz k
      exact hbound z hz k
  have hi : ContinuousOn (fun x : ℝ => x⁻¹-1) (Set.Icc (1/2) 2) :=
    (continuousOn_id.inv₀ (fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1))).sub
      continuousOn_const
  exact (hi.mul hD).sub hT

private lemma c1311_tail_one_split (q : ℝ) (hq : 0≤q) (hq1 : q≤1/16) (N : ℕ) :
    c1311T q N (fun _=>1)=c1311w q N+c1311T q (N+1) (fun _=>1) := by
  have hs := (c1311_tail_bound q hq hq1 N (fun _=>1) c1311_one_bound).1
  have h := hs.tsum_eq_zero_add
  simp only [Nat.add_zero,mul_one] at h
  unfold c1311T
  simp only [mul_one]
  calc
    _ = c1311w q N+(∑' k : ℕ, c1311w q (N+(k+1))) := h
    _ = _ := by
      apply congrArg (fun t : ℝ => c1311w q N+t)
      apply tsum_congr
      intro k
      rw [show N+(k+1)=N+1+k by omega]

private lemma c1311_tail_sign (q : ℝ) (hq : 0<q) (hq1 : q≤1/16) (N : ℕ)
    (hsmall : c1311C (N+1)*q<1/2) :
    0<(-1:ℝ)^N*c1311T q N (fun _=>1) := by
  have h := (c1311_tail_bound q hq.le hq1 (N+1) (fun _=>1) c1311_one_bound).2
  have hq' : q≤1 := by linarith
  have he : (N+1)*(N+1+1)=N*(N+1)+(2*N+2) := by ring
  have hpow : q^(2*N+2)≤q := by
    simpa only [pow_one] using pow_le_pow_of_le_one hq.le hq' (show 1≤2*N+2 by omega)
  have hC : 0≤c1311C (N+1) := by unfold c1311C; positivity
  have hb : ‖c1311T q (N+1) (fun _=>1)‖ < q^(N*(N+1))/2 := by
    apply lt_of_le_of_lt h
    rw [he,pow_add]
    calc
      _ ≤ c1311C (N+1)*(q^(N*(N+1))*q) := by gcongr
      _ = (c1311C (N+1)*q)*q^(N*(N+1)) := by ring
      _ < _ := by
        have hh := mul_lt_mul_of_pos_right hsmall (pow_pos hq (N*(N+1)))
        linarith
  rw [c1311_tail_one_split q hq.le hq1,c1311w,mul_add,← mul_assoc,← mul_pow]
  norm_num
  have hn : ‖(-1:ℝ)^N*c1311T q (N+1) (fun _=>1)‖<q^(N*(N+1))/2 := by
    simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using hb
  rw [Real.norm_eq_abs] at hn
  have hh := (abs_lt.mp hn).1
  linarith [pow_pos hq (N*(N+1))]

private lemma c1311_small_bracket (q : ℝ) (hq : 0<q) (hq1 : q<1/16)
    (m : ℕ) (hb : q*c1311B m<1/2)
    (ht : c1311C (m+2)*q<1/2) :
    ∃ x : ℝ, q≤x ∧ x≤q⁻¹ ∧ c1311F q x (m+1)=0 ∧
      (if (m+1)%2=1 then 1<x ∧ x<q⁻¹ else q<x ∧ x<1) := by
  have hqL : q<1 := by linarith
  have hi : 2<q⁻¹ := by
    rw [← one_div,lt_div_iff₀ hq]
    linarith
  have hD (x : ℝ) (hx : x∈Set.Icc (1/2:ℝ) 2) : 1/2<c1311D q x (m+1) :=
    c1311_D_pos q x hq hqL.le (by linarith [hx.1]) (hx.2.trans hi.le) m hb
  have hT (x : ℝ) (hx : x∈Set.Icc (1/2:ℝ) 2) :
      ‖c1311T q (m+1) (fun j=>x^j)‖<1/4 := by
    have h := (c1311_global_tail q x hq hqL (by linarith [hx.1])
      (hx.2.trans hi.le) (m+1)).2
    apply h.trans_lt
    have hp : q^(m+1)≤q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq.le hqL.le (show 1 ≤ m+1 by omega)
    apply (div_lt_iff₀ (by linarith : 0<1-q)).2
    linarith
  have hleft : 0<c1311F q (1/2) (m+1) := by
    have hd := hD (1/2) (by norm_num)
    have hh := hT (1/2) (by norm_num)
    rw [Real.norm_eq_abs] at hh
    unfold c1311F
    norm_num
    linarith [(abs_lt.mp hh).2]
  have hright : c1311F q 2 (m+1)<0 := by
    have hd := hD 2 (by norm_num)
    have hh := hT 2 (by norm_num)
    rw [Real.norm_eq_abs] at hh
    unfold c1311F
    norm_num
    linarith [(abs_lt.mp hh).1]
  have hsign := c1311_tail_sign q hq hq1.le (m+1) ht
  have hf1 : c1311F q 1 (m+1)= -c1311T q (m+1) (fun _=>1) := by
    simp [c1311F]
  have hc := c1311_F_cont q hq.le hq1.le (m+1)
  by_cases ho : (m+1)%2=1
  · have hs : (-1:ℝ)^(m+1)=-1 := by
      have he : m+1=2*((m+1)/2)+1 := by omega
      conv_lhs => rw [he,pow_add,pow_mul]
      norm_num
    rw [hs,neg_one_mul] at hsign
    have hmid : 0<c1311F q 1 (m+1) := by rw [hf1]; linarith
    have hc' : ContinuousOn (fun x=>c1311F q x (m+1)) (Set.Icc (1:ℝ) 2) :=
      hc.mono (fun x hx => ⟨by linarith [hx.1],hx.2⟩)
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)≤2) hc'
      (show (0:ℝ)∈Set.Icc (c1311F q 2 (m+1)) (c1311F q 1 (m+1)) from
        ⟨hright.le,hmid.le⟩)
    have hx1 : 1<x := lt_of_le_of_ne hx.1 (by intro he; rw [← he] at hz; linarith)
    exact ⟨x,by linarith [hx.1],hx.2.trans hi.le,hz,by simp only [if_pos ho]; exact ⟨hx1,hx.2.trans_lt hi⟩⟩
  · have hs : (-1:ℝ)^(m+1)=1 := by
      have he : m+1=2*((m+1)/2) := by omega
      conv_lhs => rw [he,pow_mul]
      norm_num
    rw [hs,one_mul] at hsign
    have hmid : c1311F q 1 (m+1)<0 := by rw [hf1]; linarith
    have hc' : ContinuousOn (fun x=>c1311F q x (m+1)) (Set.Icc (1/2:ℝ) 1) :=
      hc.mono (fun x hx => ⟨hx.1,by linarith [hx.2]⟩)
    obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ)≤1) hc'
      (show (0:ℝ)∈Set.Icc (c1311F q 1 (m+1)) (c1311F q (1/2) (m+1)) from
        ⟨hmid.le,hleft.le⟩)
    have hx1 : x<1 := lt_of_le_of_ne hx.2 (by intro he; rw [he] at hz; linarith)
    exact ⟨x,by linarith [hx.1],by linarith [hx.2],hz,
      by simp only [if_neg ho]; exact ⟨by linarith [hx.1],hx1⟩⟩

-- Both directions of the endpoint conversion are explicit, so the
-- selection fallback cannot be used for sufficiently small positive q.
private lemma c1311_location (q : ℝ) (hq : 0<q) (m : ℕ) (a : ℝ) :
    (ch13PLo q (m+1)<a ∧ a<ch13PHi q (m+1)) ↔
      (if (m+1)%2=1 then 1< -a*q^(2*m+1) ∧ -a*q^(2*m+1)<q⁻¹
       else q< -a*q^(2*m+1) ∧ -a*q^(2*m+1)<1) := by
  have hp : 0<q^(2*m+1) := pow_pos hq _
  have hq0 := hq.ne'
  have h1 : 2*(m+1)-1=2*m+1 := by omega
  have h2 : 2*(m+1)=2*m+2 := by omega
  have h3 : 2*(m+1)-2=2*m := by omega
  have h4 : 2*m+2-1=2*m+1 := by omega
  have ha : (q^(2*m+2))⁻¹*q^(2*m+1)=q⁻¹ := by
    rw [show 2*m+2=2*m+1+1 by omega,pow_succ,mul_inv]
    calc
      _ = ((q^(2*m+1))⁻¹*q^(2*m+1))*q⁻¹ := by ring
      _ = _ := by rw [inv_mul_cancel₀ hp.ne',one_mul]
  have hb : (q^(2*m))⁻¹*q^(2*m+1)=q := by
    rw [pow_succ,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hq0),one_mul]
  have hc : (q^(2*m+1))⁻¹*q^(2*m+1)=1 := inv_mul_cancel₀ hp.ne'
  by_cases h : (m+1)%2=1
  · simp only [ch13PLo,ch13PHi,if_pos h,h2,h4]
    constructor
    · rintro ⟨hl,hu⟩
      have hl' := mul_lt_mul_of_pos_right hl hp
      have hu' := mul_lt_mul_of_pos_right hu hp
      rw [neg_mul,ha] at hl'
      rw [neg_mul,hc] at hu'
      constructor <;> linarith
    · rintro ⟨hl,hu⟩
      constructor
      · by_contra! hn
        have hh := mul_le_mul_of_nonneg_right hn hp.le
        rw [neg_mul,ha] at hh
        linarith
      · by_contra! hn
        have hh := mul_le_mul_of_nonneg_right hn hp.le
        rw [neg_mul,hc] at hh
        linarith
  · simp only [ch13PLo,ch13PHi,if_neg h,h1,h3]
    constructor
    · rintro ⟨hl,hu⟩
      have hl' := mul_lt_mul_of_pos_right hl hp
      have hu' := mul_lt_mul_of_pos_right hu hp
      rw [neg_mul,hc] at hl'
      rw [neg_mul,hb] at hu'
      constructor <;> linarith
    · rintro ⟨hl,hu⟩
      constructor
      · by_contra! hn
        have hh := mul_le_mul_of_nonneg_right hn hp.le
        rw [neg_mul,hc] at hh
        linarith
      · by_contra! hn
        have hh := mul_le_mul_of_nonneg_right hn hp.le
        rw [neg_mul,hb] at hh
        linarith

private lemma c1311_actual_root (q : ℝ) (hq : 0<q) (hq1 : q<1/16)
    (m : ℕ) (hb : q*c1311B m<1/2) (ht : c1311C (m+2)*q<1/2) :
    let x := -ch13PartialRoot q (m+1)*q^(2*m+1)
    q≤x ∧ x≤q⁻¹ ∧ c1311F q x (m+1)=0 ∧
      ch13Correction q (m+1)=((x⁻¹-1:ℝ):ℂ) := by
  have hqL : q<1 := by linarith
  obtain ⟨z,hzl,hzu,hzf,hzb⟩ := c1311_small_bracket q hq hq1 m hb ht
  let a : ℝ := -z/q^(2*m+1)
  have hp : q^(2*m+1)≠0 := pow_ne_zero _ hq.ne'
  have hxa : -a*q^(2*m+1)=z := by dsimp [a]; field_simp [hp] <;> ring
  have hloc := (c1311_location q hq m a).2 (by rw [hxa]; exact hzb)
  have haz : ch13Partial (q:ℂ) (a:ℂ)=0 :=
    (c1311_root_iff q z hq hqL hzl hzu m).2 hzf
  have hex : ∃ a : ℝ, ch13PLo q (m+1)<a ∧ a<ch13PHi q (m+1) ∧
      ch13Partial (q:ℂ) (a:ℂ)=0 := ⟨a,hloc.1,hloc.2,haz⟩
  have hr : ch13PLo q (m+1)<ch13PartialRoot q (m+1) ∧
      ch13PartialRoot q (m+1)<ch13PHi q (m+1) ∧
      ch13Partial (q:ℂ) (ch13PartialRoot q (m+1):ℂ)=0 := by
    have he : ch13PartialRoot q (m+1)=Classical.choose hex := by
      unfold ch13PartialRoot ch13RootIn
      rw [dif_pos hex]
    rw [he]
    exact Classical.choose_spec hex
  let x := -ch13PartialRoot q (m+1)*q^(2*m+1)
  have hloc' := (c1311_location q hq m (ch13PartialRoot q (m+1))).1 ⟨hr.1,hr.2.1⟩
  change (if (m+1)%2=1 then 1<x ∧ x<q⁻¹ else q<x ∧ x<1) at hloc'
  have hi : 1≤q⁻¹ := by simpa only [inv_one] using c1311_inv_le q 1 hq hqL.le
  have hx : q≤x ∧ x≤q⁻¹ := by
    split_ifs at hloc' with h
    · exact ⟨hqL.le.trans hloc'.1.le,hloc'.2.le⟩
    · exact ⟨hloc'.1.le,hloc'.2.le.trans hi⟩
  have hx0 : 0<x := hq.trans_le hx.1
  have hroot : -x/q^(2*m+1)=ch13PartialRoot q (m+1) := by
    dsimp [x]
    field_simp [hp] <;> ring
  have hf : c1311F q x (m+1)=0 := by
    apply (c1311_root_iff q x hq hqL hx.1 hx.2 m).1
    rw [hroot]
    exact hr.2.2
  have ha0 : ch13PartialRoot q (m+1)≠0 := by
    intro hz
    have hh : x=0 := by simp [x,hz]
    exact hx0.ne' hh
  refine ⟨hx.1,hx.2,hf,?_⟩
  unfold ch13Correction
  rw [show 2*(m+1)-1=2*m+1 by omega]
  have h : -(q^(2*m+1))⁻¹ / ch13PartialRoot q (m+1)=x⁻¹ := by
    dsimp [x]
    simp only [mul_inv,neg_inv,div_eq_mul_inv]
    ring
  rw [h,Complex.ofReal_sub,Complex.ofReal_one]

-- Quadratic power remainders. A has the negative linear coefficient
-- in y=x⁻¹-1; B has the positive coefficient in r-1.
private def c1311A (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => x*(((j+1:ℕ):ℝ)+c1311A x j)

private def c1311J (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (j:ℝ)+r*c1311J r j

private def c1311Perr (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => c1311Perr x j+c1311A x (j+1)+c1311J (x⁻¹) (j+1)

private lemma c1311_A_exact (x : ℝ) (hx : x≠0) (j : ℕ) :
    x^j=1-(j:ℝ)*(x⁻¹-1)+(x⁻¹-1)^2*c1311A x j := by
  let y := x⁻¹-1
  have hy : x*y=1-x := by dsimp [y]; rw [mul_sub,mul_inv_cancel₀ hx,mul_one]
  change x^j=1-(j:ℝ)*y+y^2*c1311A x j
  induction j with
  | zero => norm_num [c1311A]
  | succ j ih =>
    rw [pow_succ',ih,c1311A,Nat.cast_succ]
    linear_combination (1-((j:ℝ)+1)*y)*hy

private lemma c1311_J_exact (r : ℝ) (j : ℕ) :
    r^j=1+(j:ℝ)*(r-1)+(r-1)^2*c1311J r j := by
  induction j with
  | zero => norm_num [c1311J]
  | succ j ih => rw [pow_succ',ih,c1311J,Nat.cast_succ]; ring

private lemma c1311_P_exact (x : ℝ) (hx : x≠0) (j : ℕ) :
    c1311p x j=(2*(j:ℝ)+1)+(x⁻¹-1)^2*c1311Perr x j := by
  induction j with
  | zero => norm_num [c1311p,c1311Perr]
  | succ j ih =>
    rw [c1311p,ih,c1311_A_exact x hx (j+1),c1311_J_exact (x⁻¹) (j+1),c1311Perr]
    push_cast
    ring

private lemma c1311_A_bound (x : ℝ) (hx : ‖x‖≤2) (j : ℕ) :
    ‖c1311A x j‖≤(8:ℝ)^j := by
  induction j with
  | zero => norm_num [c1311A]
  | succ j ih =>
    rw [c1311A,norm_mul,pow_succ]
    calc
      _ ≤ 2*(‖((j+1:ℕ):ℝ)‖+‖c1311A x j‖) :=
        mul_le_mul hx (norm_add_le _ _) (norm_nonneg _) (by norm_num)
      _ ≤ 2*((8:ℝ)^j+8^j) := by
        gcongr
        simpa only [Nat.cast_succ,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(j:ℝ)+1)] using c1311_nat_bound j
      _ ≤ _ := by nlinarith [pow_nonneg (show (0:ℝ)≤8 by norm_num) j]

private lemma c1311_J_bound (r : ℝ) (hr : ‖r‖≤2) (j : ℕ) :
    ‖c1311J r j‖≤(8:ℝ)^j := by
  induction j with
  | zero => norm_num [c1311J]
  | succ j ih =>
    rw [c1311J,pow_succ]
    calc
      _ ≤ ‖(j:ℝ)‖+‖r*c1311J r j‖ := norm_add_le _ _
      _ ≤ (8:ℝ)^j+2*8^j := by
        rw [norm_mul]
        exact add_le_add (c1311_j_bound j)
          (mul_le_mul hr ih (norm_nonneg _) (by norm_num))
      _ ≤ _ := by nlinarith [pow_nonneg (show (0:ℝ)≤8 by norm_num) j]

private lemma c1311_Perr_bound (x : ℝ) (hx : ‖x‖≤2) (hi : ‖x⁻¹‖≤2) (j : ℕ) :
    ‖c1311Perr x j‖≤(32:ℝ)^j := by
  induction j with
  | zero => norm_num [c1311Perr]
  | succ j ih =>
    have hp : (8:ℝ)^j≤32^j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    rw [c1311Perr]
    calc
      _ ≤ ‖c1311Perr x j‖+‖c1311A x (j+1)‖+‖c1311J (x⁻¹) (j+1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (32:ℝ)^j+8^(j+1)+8^(j+1) :=
        add_le_add (add_le_add ih (c1311_A_bound x hx _)) (c1311_J_bound _ hi _)
      _ ≤ (32:ℝ)^(j+1) := by
        rw [pow_succ (8:ℝ),pow_succ (32:ℝ)]
        linarith [pow_nonneg (show (0:ℝ)≤32 by norm_num) j]

private lemma c1311_D_exact (q x : ℝ) (hx : x≠0) (N : ℕ) :
    c1311D q x N=c1311D q 1 N+(x⁻¹-1)^2*
      (∑ j ∈ Finset.range N, c1311w q j*c1311Perr x j) := by
  unfold c1311D
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [c1311_P_exact x hx,c1311_p_one]
  ring

private lemma c1311_E_bound (q x : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (hx : ‖x‖≤2) (hi : ‖x⁻¹‖≤2) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, c1311w q j*c1311Perr x j‖≤c1311E N := by
  apply (norm_sum_le _ _).trans
  unfold c1311E
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul,c1311_w_norm q hq]
  calc
    _ ≤ 1*(32:ℝ)^j := mul_le_mul (pow_le_one₀ hq hq1)
      (c1311_Perr_bound x hx hi j) (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

private lemma c1311_T_exact (q x : ℝ) (hq : 0≤q) (hq1 : q≤1/16)
    (hx0 : x≠0) (hx : ‖x‖≤2) (N : ℕ) :
    c1311T q N (fun j=>x^j)=c1311T q N (fun _=>1)-
      (x⁻¹-1)*c1311T q N (fun j=>(j:ℝ))+
      (x⁻¹-1)^2*c1311T q N (c1311A x) := by
  let y := x⁻¹-1
  have h0 := (c1311_tail_bound q hq hq1 N (fun _=>1) c1311_one_bound).1
  have h1 := ((c1311_tail_bound q hq hq1 N (fun j=>(j:ℝ)) c1311_j_bound).1).mul_left y
  have h2 := ((c1311_tail_bound q hq hq1 N (c1311A x) (c1311_A_bound x hx)).1).mul_left (y^2)
  unfold c1311T
  change (∑' k : ℕ, c1311w q (N+k)*x^(N+k)) =
      (∑' k : ℕ, c1311w q (N+k)*1)-y*(∑' k : ℕ, c1311w q (N+k)*((N+k:ℕ):ℝ))+
        y^2*(∑' k : ℕ, c1311w q (N+k)*c1311A x (N+k))
  rw [← tsum_mul_left,← tsum_mul_left,← (h0.tsum_sub h1),← ((h0.sub h1).tsum_add h2)]
  apply tsum_congr
  intro k
  rw [c1311_A_exact x hx0 (N+k)]
  dsimp only [y]
  ring

private lemma c1311_S_split (q : ℝ) (hq : 0≤q) (hq1 : q≤1/16) (N : ℕ) :
    c1311S q=c1311D q 1 N+c1311T q N (fun j=>2*(j:ℝ)+1) := by
  have hs := (c1311_tail_bound q hq hq1 0 (fun j=>2*(j:ℝ)+1) c1311_2j1_bound).1
  simp only [Nat.zero_add] at hs
  unfold c1311S c1311T c1311D
  simp only [Nat.zero_add,c1311_p_one]
  simpa only [add_comm] using (hs.sum_add_tsum_nat_add N).symm

private lemma c1311_U_split (q : ℝ) (hq : 0≤q) (hq1 : q≤1/16) (N : ℕ) :
    c1311T q N (fun j=>2*(j:ℝ)+1)=c1311T q N (fun j=>(j:ℝ))+c1311U q N := by
  have h1 := (c1311_tail_bound q hq hq1 N (fun j=>(j:ℝ)) c1311_j_bound).1
  have h2 := (c1311_tail_bound q hq hq1 N (fun j=>(j:ℝ)+1) c1311_j1_bound).1
  change (∑' k : ℕ, c1311w q (N+k)*(2*((N+k:ℕ):ℝ)+1)) =
    (∑' k : ℕ, c1311w q (N+k)*((N+k:ℕ):ℝ))+
      (∑' k : ℕ, c1311w q (N+k)*(((N+k:ℕ):ℝ)+1))
  rw [← h1.tsum_add h2]
  apply tsum_congr
  intro k
  ring

private lemma c1311_S_pos (q : ℝ) (hq : 0≤q) (hq1 : q≤1/16) :
    1/2<c1311S q := by
  have h := (c1311_tail_bound q hq hq1 1 (fun j=>2*(j:ℝ)+1) c1311_2j1_bound).2
  rw [Real.norm_eq_abs,abs_le] at h
  rw [c1311_S_split q hq hq1 1]
  have hd : c1311D q 1 1=1 := by simp [c1311D,c1311w,c1311p]
  rw [hd]
  norm_num [c1311C] at h
  nlinarith [mul_nonneg hq (sub_nonneg.mpr hq1)]

-- Elementary error algebra; no dependence on the root construction here.
private lemma c1311_finish (Q C B S T U A E y : ℝ)
    (hQ : 0≤Q) (hQ1 : Q≤1) (hC : 0≤C) (hB : 0≤B) (hS : 1/2<S)
    (hT : ‖T‖≤C*Q) (hU : ‖U‖≤C*Q) (hA : ‖A‖≤C*Q)
    (hE : ‖E‖≤B) (hy : ‖y‖≤2*C*Q)
    (he : S*y=T+U*y+y^2*A-y^3*E) :
    ‖y-T/S-U*T/S^2‖≤
      (2*(C*(2*(2*C^2+4*C^3+8*B*C^3))+4*C^3+8*B*C^3))*Q^3 := by
  have hS0 : 0<S := by linarith
  have hI : ‖S⁻¹‖≤2 := by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hS0),← one_div]
    apply (div_le_iff₀ hS0).2
    linarith
  let R := y^2*A-y^3*E
  let K := 4*C^3+8*B*C^3
  have hK : 0≤K := by dsimp [K]; positivity
  have hR : ‖R‖≤K*Q^3 := by
    dsimp only [R,K]
    calc
      _ ≤ ‖y^2*A‖+‖y^3*E‖ := norm_sub_le _ _
      _ = ‖y‖^2*‖A‖+‖y‖^3*‖E‖ := by simp only [norm_mul,norm_pow]
      _ ≤ (2*C*Q)^2*(C*Q)+(2*C*Q)^3*B := by gcongr
      _ = _ := by ring
  have he1 : y-T/S=(U*y+R)*S⁻¹ := by
    dsimp [R]
    field_simp [hS0.ne'] <;> linear_combination he
  have hq3 : Q^3≤Q^2 := by
    rw [pow_succ Q 2]
    exact mul_le_of_le_one_right (sq_nonneg _) hQ1
  have hfirst : ‖y-T/S‖≤(2*(2*C^2+K))*Q^2 := by
    rw [he1,norm_mul]
    calc
      _ ≤ (‖U*y‖+‖R‖)*2 :=
        mul_le_mul (norm_add_le _ _) hI (norm_nonneg _) (by positivity)
      _ ≤ ((C*Q)*(2*C*Q)+K*Q^3)*2 := by
        rw [norm_mul]
        gcongr
      _ ≤ ((C*Q)*(2*C*Q)+K*Q^2)*2 := by gcongr
      _ = _ := by ring
  have hlast : y-T/S-U*T/S^2=(U*(y-T/S)+R)*S⁻¹ := by
    dsimp [R]
    field_simp [hS0.ne'] <;> first | linear_combination S*he | linear_combination S^2*he | linear_combination he
  rw [hlast,norm_mul]
  calc
    _ ≤ (‖U*(y-T/S)‖+‖R‖)*2 :=
      mul_le_mul (norm_add_le _ _) hI (norm_nonneg _) (by positivity)
    _ ≤ ((C*Q)*((2*(2*C^2+K))*Q^2)+K*Q^3)*2 := by
      rw [norm_mul]
      gcongr
    _ = _ := by dsimp [K]; ring

private lemma c1311_S_cast (q : ℝ) : ch13S (q:ℂ)=(c1311S q:ℂ) := by
  unfold ch13S c1311S c1311T
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  simp only [Nat.zero_add,c1311w,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast,
    show j*j+j=j*(j+1) by ring]
  norm_num <;> ring

private lemma c1311_Y1_cast (q : ℝ) (N : ℕ) :
    ch13RamY1 (q:ℂ) N=((c1311T q N (fun _=>1)/c1311S q:ℝ):ℂ) := by
  rw [ch13RamY1,c1311_S_cast,Complex.ofReal_div]
  congr 1
  unfold c1311T
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  simp [c1311w,Nat.add_comm N k]

private lemma c1311_Y2_cast (q : ℝ) (N : ℕ) :
    ch13RamY2 (q:ℂ) N=
      ((c1311U q N*c1311T q N (fun _=>1)/c1311S q^2:ℝ):ℂ) := by
  rw [ch13RamY2,c1311_S_cast,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow]
  congr 1
  · congr 1
    · unfold c1311U c1311T
      rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro k
      simp only [c1311w,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,
        Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_natCast,Nat.cast_succ]
      rw [Nat.add_comm N k]
      ring
    · unfold c1311T
      rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro k
      simp [c1311w,Nat.add_comm N k]

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter Asymptotics
open scoped BigOperators Topology
theorem solution (N : ℕ) (hN : 0 < N) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => ch13Correction q N - ch13RamY1 (q : ℂ) N - ch13RamY2 (q : ℂ) N) (fun q : ℝ => q ^ (3 * N * N + 3 * N)) := by
  cases N with
  | zero => omega
  | succ m =>
    let N : ℕ := m+1
    let C : ℝ := c1311C N
    let B : ℝ := c1311E N
    let K : ℝ := 2*(C*(2*(2*C^2+4*C^3+8*B*C^3))+4*C^3+8*B*C^3)
    have hC : 0≤C := by dsimp [C,c1311C]; positivity
    have hB : 0≤B := by
      dsimp [B,c1311E]
      exact Finset.sum_nonneg fun _ _ => by positivity
    have hsmall (d : ℝ) : ∀ᶠ q : ℝ in nhds (0:ℝ), q*d<1/2 := by
      have hc : ContinuousAt (fun q : ℝ => q*d) 0 := by fun_prop
      have h := hc.tendsto
      simp only [zero_mul] at h
      exact h.eventually (eventually_lt_nhds (by norm_num))
    rw [isBigO_iff]
    refine ⟨K,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ)<1/16 by norm_num)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))),
      (hsmall (c1311B m)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))),
      (hsmall (c1311C (m+2))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with q hq hq1 hb ht
    change 0<q at hq
    have hqL : q<1 := by linarith
    let x : ℝ := -ch13PartialRoot q N*q^(2*m+1)
    let y : ℝ := x⁻¹-1
    let Q : ℝ := q^(N*(N+1))
    have hQ : 0≤Q := by dsimp [Q]; positivity
    have hQ1 : Q≤1 := pow_le_one₀ hq.le hqL.le
    have hr := c1311_actual_root q hq hq1 m hb (by simpa only [mul_comm] using ht)
    change q≤x ∧ x≤q⁻¹ ∧ c1311F q x N=0 ∧
      ch13Correction q N=(y:ℂ) at hr
    obtain ⟨hxl,hxu,hroot,hcorr⟩ := hr
    have hx0 : 0<x := hq.trans_le hxl
    have hD : 1/2<c1311D q x N := c1311_D_pos q x hq hqL.le hxl hxu m hb
    have hF : y*c1311D q x N=c1311T q N (fun j=>x^j) := by
      apply sub_eq_zero.mp
      exact hroot
    have hD0 : 0<c1311D q x N := by linarith
    have hDnorm : ‖c1311D q x N‖=c1311D q x N := by
      rw [Real.norm_eq_abs,abs_of_pos hD0]
    have hy0 : ‖y‖<1/2 := by
      have hh := (c1311_global_tail q x hq hqL hx0.le hxu N).2
      rw [← hF,norm_mul,hDnorm] at hh
      have hp : q^N≤q := by
        simpa only [pow_one] using pow_le_pow_of_le_one hq.le hqL.le
          (show 1≤N by dsimp [N]; omega)
      have hlt : q^N/(1-q)<1/4 := by
        apply (div_lt_iff₀ (by linarith : 0<1-q)).2
        linarith
      have h := hh.trans_lt hlt
      by_contra! hn
      have hh' : (1:ℝ)/4 ≤ ‖y‖*c1311D q x N := by
        calc
          (1:ℝ)/4 = (1/2)*(1/2) := by norm_num
          _ ≤ _ := mul_le_mul hn hD.le (by norm_num : (0:ℝ)≤1/2) (norm_nonneg y)
      exact (not_le_of_gt h) hh'
    have hyAbs : -(1/2:ℝ)<y ∧ y<1/2 := by
      exact abs_lt.mp (by simpa only [Real.norm_eq_abs] using hy0)
    have hix : x⁻¹=1+y := by dsimp [y]; ring
    have hix0 : 0<x⁻¹ := inv_pos.mpr hx0
    have hixBound : ‖x⁻¹‖≤2 := by
      rw [Real.norm_eq_abs,abs_of_pos hix0,hix]
      linarith [hyAbs.2]
    have hxBound : ‖x‖≤2 := by
      rw [Real.norm_eq_abs,abs_of_pos hx0]
      have hp : x⁻¹*x=1 := inv_mul_cancel₀ hx0.ne'
      have hl : 1/2≤x⁻¹ := by rw [hix]; linarith [hyAbs.1]
      have hh := mul_le_mul_of_nonneg_right hl hx0.le
      rw [hp] at hh
      linarith
    have hTx := (c1311_tail_bound q hq.le hq1.le N (fun j=>x^j)
      (c1311_power_bound x hxBound)).2
    change ‖c1311T q N (fun j=>x^j)‖≤C*Q at hTx
    have hy : ‖y‖≤2*C*Q := by
      rw [← hF,norm_mul,hDnorm] at hTx
      have h := mul_le_mul_of_nonneg_left hD.le (norm_nonneg y)
      linarith
    let S := c1311S q
    let T := c1311T q N (fun _=>1)
    let U := c1311U q N
    let A := c1311T q N (c1311A x)
    let E := ∑ j ∈ Finset.range N, c1311w q j*c1311Perr x j
    have hS : 1/2<S := c1311_S_pos q hq.le hq1.le
    have hT : ‖T‖≤C*Q := (c1311_tail_bound q hq.le hq1.le N (fun _=>1) c1311_one_bound).2
    have hU : ‖U‖≤C*Q :=
      (c1311_tail_bound q hq.le hq1.le N (fun j=>(j:ℝ)+1) c1311_j1_bound).2
    have hA : ‖A‖≤C*Q :=
      (c1311_tail_bound q hq.le hq1.le N (c1311A x) (c1311_A_bound x hxBound)).2
    have hE : ‖E‖≤B := c1311_E_bound q x hq.le hqL.le hxBound hixBound N
    have hde := c1311_D_exact q x hx0.ne' N
    have hte := c1311_T_exact q x hq.le hq1.le hx0.ne' hxBound N
    have hse := c1311_S_split q hq.le hq1.le N
    rw [c1311_U_split q hq.le hq1.le N] at hse
    change c1311D q x N=c1311D q 1 N+y^2*E at hde
    change c1311T q N (fun j=>x^j)=T-y*c1311T q N (fun j=>(j:ℝ))+y^2*A at hte
    change S=c1311D q 1 N+(c1311T q N (fun j=>(j:ℝ))+U) at hse
    have he : S*y=T+U*y+y^2*A-y^3*E := by
      rw [hde,hte] at hF
      linear_combination hF+y*hse
    have hf := c1311_finish Q C B S T U A E y hQ hQ1 hC hB hS hT hU hA hE hy he
    change ‖y-T/S-U*T/S^2‖≤K*Q^3 at hf
    change ‖ch13Correction q N-ch13RamY1 (q:ℂ) N-ch13RamY2 (q:ℂ) N‖≤
      K*‖q^(3*N*N+3*N)‖
    rw [hcorr,c1311_Y1_cast,c1311_Y2_cast,← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real]
    rw [norm_pow,Real.norm_eq_abs q,abs_of_pos hq]
    have hpow : Q^3=q^(3*N*N+3*N) := by
      dsimp [Q]
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow] at hf
    exact hf
