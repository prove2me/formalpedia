-- Prove2me | solution 1 for RamanujanLostNotebook.PartV.entry_11_1_1
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T07:26:36.746275+00:00
-- url     : https://prove2.me/submissions/ebb9db98-6962-43b5-b8ba-3a697adf16c0

import Mathlib
import Definitions.hex_33.hex_af.Def_RamanujanLostNotebook_PartV_ch11_ch11H
import Definitions.hex_f2.hex_c5.Def_RamanujanLostNotebook_PartV_shared_mockChi10
import Definitions.hex_ee.hex_0b.Def_RamanujanLostNotebook_PartV_shared_mockPhi10
import Definitions.hex_98.hex_ca.Def_RamanujanLostNotebook_PartV_shared_mockPsi10
import Definitions.hex_ef.hex_39.Def_RamanujanLostNotebook_PartV_shared_qPoch
import Definitions.hex_10.hex_3c.Def_RamanujanLostNotebook_PartV_shared_thetaPhi
import Definitions.hex_82.hex_02.Def_RamanujanLostNotebook_PartV_shared_thetaPsi

open RamanujanLostNotebook.PartV

open Filter Topology
noncomputable section
set_option maxHeartbeats 1600000

private structure Disk (q : ℂ) : Prop where
  nz : q ≠ 0
  lt : ‖q‖ < 1

private def P (a q : ℂ) := ∏' i : ℕ, (1 - a*q^i)
private def J (q : ℂ) := P q q
private def s (j : ℤ) : ℂ := (-1)^j
private def T (j : ℤ) := j*(j+1)/2

variable {q x y : ℂ}

private lemma Disk.pow (h : Disk q) {m : ℕ} (hm : 0 < m) : Disk (q^m) :=
  ⟨pow_ne_zero _ h.nz, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h.lt hm.ne'⟩

private lemma Disk.neg (h : Disk q) : Disk (-q) :=
  ⟨neg_ne_zero.mpr h.nz, by simpa using h.lt⟩

private lemma Disk.pos (h : Disk q) : 0 < ‖q‖ := norm_pos_iff.mpr h.nz

private lemma Disk.fac (h : Disk q) (hx : ‖x‖ < 1) (n : ℕ) : 1-x*q^n ≠ 0 := by
  refine sub_ne_zero.mpr fun he => ?_
  have : ‖x*q^n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) h.lt.le)) hx
  rw [← he, norm_one] at this
  exact lt_irrefl _ this

private lemma Disk.fq (h : Disk q) (n : ℕ) : 1-q^(n+1) ≠ 0 := by
  rw [pow_succ']; exact h.fac h.lt _

private lemma ps (a q : ℂ) (n : ℕ) :
    qPoch a q (n+1) = qPoch a q n * (1-a*q^n) := Finset.prod_range_succ _ _

private lemma Disk.pm (h : Disk q) (a : ℂ) : Multipliable fun i : ℕ => 1-a*q^i := by
  simp only [sub_eq_add_neg]
  exact multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one h.lt).mul_left a).neg.norm)

private lemma Disk.plim (h : Disk q) (a : ℂ) :
    Tendsto (qPoch a q) atTop (𝓝 (P a q)) := (h.pm a).hasProd.tendsto_prod_nat

private lemma Disk.pnz (h : Disk q) (hx : ‖x‖ < 1) : P x q ≠ 0 := by
  simp only [P, sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (fun i => by simpa [sub_eq_add_neg] using h.fac hx i)
    (((summable_geometric_of_norm_lt_one h.lt).mul_left x).neg.norm)

private lemma Disk.jnz (h : Disk q) : J q ≠ 0 := h.pnz h.lt

private lemma sa (i j : ℤ) : s (i+j) = s i*s j := zpow_add₀ (by norm_num) _ _
private lemma sn (i : ℤ) : s (-i) = s i := by
  simp only [s, zpow_neg, ← inv_zpow, inv_neg, inv_one]
private lemma ss (i : ℤ) : s (i+1) = -s i := by rw [sa]; simp [s]
private lemma s2 (i : ℤ) : s (2*i) = 1 := by simp [s, zpow_mul]
private lemma sqs (i : ℤ) : s i*s i = 1 := by rw [← sa,← two_mul,s2]
private lemma ns (i : ℤ) : ‖s i‖ = 1 := by simp [s, norm_zpow]
private lemma zp (r : ℂ) (a : ℕ) (j : ℤ) : (r^a)^j = r^((a:ℤ)*j) := by
  rw [zpow_mul,zpow_natCast]

private lemma t2 (i : ℤ) : 2*T i = i*(i+1) := by
  have : 2 ∣ i*(i+1) := by
    rcases Int.even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact ⟨j*(j+j+1), by ring⟩
    · exact ⟨(2*j+1)*(j+1), by ring⟩
  exact Int.mul_ediv_cancel' this

private lemma ts (i : ℤ) : T (i+1) = T i+i+1 := by linarith [t2 i,t2 (i+1)]
private lemma tn (i : ℤ) : T (-i) = T i-i := by linarith [t2 i,t2 (-i)]
private lemma tc (i : ℕ) : T i = ((i*(i+1)/2 : ℕ) : ℤ) := by simp [T,Int.natCast_ediv]

private lemma Disk.geo (h : Disk q) : Summable fun j : ℤ => ‖q‖^|j| := by
  have ht := summable_geometric_of_lt_one (norm_nonneg q) h.lt
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using And.intro ht ht

private lemma Disk.gauss (h : Disk q) (a b c : ℤ) (ha : 0 < a) :
    Summable fun j : ℤ => ‖q‖^(a*j^2+b*j+c) := by
  refine .of_nonneg_of_le (fun j => by exact zpow_nonneg (norm_nonneg _) _)
    (f := fun j => ‖q‖^(c-(|b|+1)^2)*‖q‖^|j|) (fun j => ?_) (h.geo.mul_left _)
  rw [← zpow_add₀ h.pos.ne']
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  have hh := neg_abs_le (b*j)
  rw [abs_mul] at hh
  nlinarith [sq_abs j, sq_nonneg (|j| - (|b|+1)), sq_nonneg (|b|+1),
    mul_le_mul_of_nonneg_right ha (sq_nonneg j), abs_nonneg j,
    mul_nonneg (abs_nonneg b) (abs_nonneg j)]

-- Diagonal coefficients of the two cones. The reflection fixes the boundary convention.
private def Dp (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 2
  | n+2 => 2+q^(n+1)*Dp q n

private def D (q : ℂ) (j : ℤ) :=
  if 0 ≤ j then Dp q j.toNat else 2-Dp q (-j).toNat

private lemma dn (q : ℂ) (j : ℤ) : D q (-j) = 2-D q j := by
  rcases lt_trichotomy 0 j with h|rfl|h
  · simp [D,h.le,h.not_ge]
  · norm_num [D,Dp]
  simp [D,h.le,h.not_ge]

private lemma Disk.dd (h : Disk q) (j : ℤ) :
    D q (j+2) = 2+q^(j+1)*D q j := by
  have pos (n : ℕ) : D q ((n:ℤ)+2) = 2+q^((n:ℤ)+1)*D q n := by
    rw [← Nat.cast_succ, zpow_natCast]
    simp [D,show 0 ≤ (n:ℤ)+2 by omega,Int.toNat_add,Dp]
  rcases le_or_gt 0 j with hj|hj
  · lift j to ℕ using hj; exact pos j
  by_cases he : j = -1
  · norm_num [he,D,Dp]
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = -((n:ℤ)+2) := ⟨(-j-2).toNat,by omega⟩
  rw [show -((n:ℤ)+2)+2 = -(n:ℤ) by ring, dn,dn,pos,
    show -((n:ℤ)+2)+1 = -((n:ℤ)+1) by ring,zpow_neg]
  have := zpow_ne_zero ((n:ℤ)+1) h.nz
  field_simp
  ring

private lemma Disk.dr (h : Disk q) (j : ℤ) :
    D q (-(j+2)) = -(q^(j+1)*D q j) := by rw [dn,h.dd]; ring

private lemma Disk.db (h : Disk q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ‖D q j‖ ≤ B := by
  let b := 2/(1-‖q‖)
  have hb : 0 < b := div_pos (by norm_num) (sub_pos.mpr h.lt)
  have he : b*(1-‖q‖) = 2 := div_mul_cancel₀ _ (sub_pos.mpr h.lt).ne'
  have hp (n : ℕ) : ‖Dp q n‖ ≤ b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => rw [Dp,norm_one]; nlinarith [norm_nonneg q]
      | 1 => rw [Dp,show ‖(2:ℂ)‖ = 2 by norm_num]; nlinarith [norm_nonneg q]
      | n+2 =>
        rw [Dp]
        apply (norm_add_le ..).trans
        rw [norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
        have hh := pow_le_pow_of_le_one (norm_nonneg q) h.lt.le (show 1 ≤ n+1 by omega)
        rw [pow_one] at hh
        nlinarith [mul_le_mul hh (ih n (by omega)) (norm_nonneg _) (norm_nonneg _)]
  refine ⟨2+b, by positivity, fun j => ?_⟩
  unfold D
  split
  · exact (hp _).trans (by linarith)
  apply (norm_sub_le ..).trans
  simpa using add_le_add (le_refl (2:ℝ)) (hp (-j).toNat)

-- Reciprocal factorials, extended by zero so all kernel shifts are unconditional.
private def Iq (q : ℂ) (i : ℤ) : ℂ := if 0 ≤ i then (qPoch q q i.toNat)⁻¹ else 0
private lemma iNat (q : ℂ) (n : ℕ) : Iq q n = (qPoch q q n)⁻¹ := by simp [Iq]
private lemma Disk.ip (h : Disk q) (i : ℤ) :
    Iq q (i-1) = (1-q^i)*Iq q i := by
  by_cases hi : 0 < i
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = ((n+1 : ℕ) : ℤ) := ⟨(i-1).toNat, by omega⟩
    rw [hn, show ((n+1 : ℕ) : ℤ)-1 = n by omega, iNat, iNat, ps, zpow_natCast, pow_succ']
    have ht := h.fac h.lt n
    field_simp
  by_cases he : i = 0
  · simp [he, Iq]
  simp [Iq, show ¬0 ≤ i by omega, show ¬1 ≤ i by omega]

private lemma Disk.ilim (h : Disk q) :
    Tendsto (fun n : ℕ => Iq q n) atTop (𝓝 (J q)⁻¹) := by
  simp_rw [iNat]
  exact (h.plim q).inv₀ h.jnz

private lemma Disk.ib (h : Disk q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖Iq q i‖ ≤ B := by
  obtain ⟨B,hB⟩ := h.ilim.norm.bddAbove_range
  refine ⟨B, (norm_nonneg _).trans (hB ⟨0,rfl⟩), fun i => ?_⟩
  by_cases hi : 0 ≤ i
  · exact hB ⟨i.toNat, by simp [hi]⟩
  simpa [Iq,hi] using (norm_nonneg _).trans (hB ⟨0,rfl⟩)

private def K (q : ℂ) (n : ℕ) (j : ℤ) := Iq q (n+j+1)*Iq q (n-j)
private def M (q : ℂ) (n : ℕ) (a : ℤ → ℂ) := ∑' j, K q n j*a j
private def A (q : ℂ) (j : ℤ) := s j*q^(T j)*D q j

private lemma ks (q : ℂ) (n : ℕ) (a : ℤ → ℂ) : Summable fun j => K q n j*a j := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(n:ℤ)-1) n)
  intro j hj
  rw [Finset.mem_Icc] at hj
  rcases lt_or_ge j (-(n:ℤ)-1) with h|h
  · simp [K,Iq,show ¬0 ≤ (n:ℤ)+j+1 by omega]
  simp [K,Iq,show ¬j ≤ (n:ℤ) by omega]

private lemma kneg (q : ℂ) (n : ℕ) (j : ℤ) : K q n (-(j+1)) = K q n j := by
  unfold K
  rw [show (n:ℤ)+ -(j+1)+1 = n-j by ring,show (n:ℤ)- -(j+1)=n+j+1 by ring,mul_comm]

private lemma Disk.kp (h : Disk q) (n : ℕ) (j : ℤ) :
    K q n j*(1-q^(n+1)*q^j) = Iq q (n+j)*Iq q (n-j) := by
  rw [← zpow_natCast, ← zpow_add₀ h.nz,show ((n+1:ℕ):ℤ)+j = n+j+1 by omega,
    K,mul_right_comm,mul_comm (Iq q _),← h.ip,add_sub_cancel_right]

private lemma Disk.km (h : Disk q) (n : ℕ) (j : ℤ) :
    K q n j*(1-q^n*q^(-j)) = Iq q (n+j+1)*Iq q (n-j-1) := by
  rw [← zpow_natCast, ← zpow_add₀ h.nz,← sub_eq_add_neg,K,mul_assoc,
    mul_comm (Iq q ((n:ℤ)-j)),← h.ip]

private lemma cancel (f : ℤ → ℂ) (c : ℤ) (hf : ∀ j, f (c-j) = -f j) : ∑' j, f j = 0 := by
  have e := (Equiv.subLeft c).tsum_eq f
  simp only [Equiv.subLeft_apply,hf,tsum_neg] at e
  linear_combination -e/2

private lemma Disk.mp (h : Disk q) (n : ℕ) :
    M q n (fun j => q^j*A q j) = q^n*M q n (A q) := by
  unfold M
  apply sub_eq_zero.mp
  rw [← tsum_mul_left, ← (ks ..).tsum_sub ((ks ..).mul_left _)]
  have e (j : ℤ) : K q n j*(q^j*A q j) - q^n*(K q n j*A q j) =
      Iq q (n+j+1)*Iq q (n-j-1)*(q^j*A q j) := by
    rw [← h.km,zpow_neg]
    have := zpow_ne_zero j h.nz
    field_simp
  simp_rw [e]
  apply cancel _ (-2)
  intro j
  have ee : q^(-2-j)*A q (-2-j) = -(q^j*A q j) := by
    rw [show -2-j = -(j+2) by ring,A,A,h.dr,sn,sa,show s 2 = 1 by norm_num [s],
      show T (-(j+2)) = T j+j+1 by linarith [t2 (-(j+2)),t2 j]]
    simp only [mul_one,mul_neg,mul_assoc,mul_left_comm _ (s j),← mul_assoc (q^(_ : ℤ)) (q^(_ : ℤ)),
      ← zpow_add₀ h.nz]
    ring_nf
  rw [ee, show (n:ℤ)+(-2-j)+1 = n-j-1 by ring,
    show (n:ℤ)-(-2-j)-1=n+j+1 by ring]
  ring

private def E (q : ℂ) (j : ℤ) := s j*q^(T (-j))
private def L (q : ℂ) (n : ℕ) (j : ℤ) := Iq q (n+j)*Iq q (n-j)

private lemma ls (q : ℂ) (n : ℕ) (a : ℤ → ℂ) : Summable fun j => L q n j*a j := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(n:ℤ)) n)
  intro j hj
  rw [Finset.mem_Icc] at hj
  rcases lt_or_ge j (-(n:ℤ)) with h|h
  · simp [L,Iq,show ¬0 ≤ (n:ℤ)+j by omega]
  simp [L,Iq,show ¬j ≤ (n:ℤ) by omega]

private lemma ln' (q : ℂ) (n : ℕ) (j : ℤ) : L q n (-j) = L q n j := by
  simp [L,sub_eq_add_neg,mul_comm]

private lemma Disk.euler0 (h : Disk q) (n : ℕ) :
    ∑' j, L q (n+1) j*E q j = 0 := by
  let m := n+1
  have e : ∑' j, L q m j*E q (-j) = ∑' j, L q m j*E q j := by
    simpa only [Equiv.neg_apply,ln'] using
      (Equiv.neg ℤ).tsum_eq (fun j => L q m j*E q j)
  refine (mul_eq_zero.mp (show (1-q^(n+1))*(∑' j, L q (n+1) j*E q j) = 0 from ?_)).resolve_left (h.fq n)
  rw [sub_mul,one_mul,← e]
  conv_lhs => rhs; rw [e,← tsum_mul_left]
  rw [← (ls ..).tsum_sub ((ls ..).mul_left _)]
  have key (j : ℤ) : L q m j*E q (-j)-q^m*(L q m j*E q j) =
      Iq q (m+j)*Iq q (m-j-1)*E q (-j) := by
    have u : E q j = q^(-j)*E q (-j) := by
      rw [E,E,neg_neg,sn,tn,mul_left_comm,← zpow_add₀ h.nz]; ring_nf
    rw [u,h.ip,sub_eq_add_neg (m:ℤ) j,zpow_add₀ h.nz,zpow_natCast,L]
    ring
  change (∑' j, (L q m j*E q (-j)-q^m*(L q m j*E q j))) = 0
  simp_rw [key]
  apply cancel _ (-1)
  intro j
  rw [show (m:ℤ)+(-1-j)=m-j-1 by ring,show (m:ℤ)-(-1-j)-1=m+j by ring,
    show -(-1-j)=j+1 by ring, E,E,ss,sn,neg_neg,tn,ts]
  ring_nf

private lemma Disk.mm (h : Disk q) (n : ℕ) :
    M q (n+1) (fun j => q^(-j)*A q j) =
      (q^(n+1+1)-1+q^(n+1+1)*q^(n+1))*M q (n+1) (A q) := by
  let m := n+1
  have r : ∑' j, L q m j*A q (-j) = ∑' j, L q m j*A q j := by
    simpa only [Equiv.neg_apply,ln'] using
      (Equiv.neg ℤ).tsum_eq (fun j => L q m j*A q j)
  have u : (∑' j, L q m j*(q^(-j)*A q j)) + (∑' j, L q m j*A q (-j)) =
      2*∑' j, L q m j*E q j := by
    rw [← (ls ..).tsum_add (ls ..),← tsum_mul_left]
    apply tsum_congr
    intro j
    have he : q^(-j)*A q j = E q j*D q j := by
      rw [A,E,tn,sub_eq_neg_add, zpow_add₀ h.nz]; ring
    rw [he,A,E,dn,sn]; ring
  have v (a : ℤ → ℂ) : ∑' j, L q m j*a j =
      M q m a-q^(m+1)*M q m (fun j => q^j*a j) := by
    unfold M
    rw [← tsum_mul_left,← (ks ..).tsum_sub ((ks ..).mul_left _)]
    apply tsum_congr
    intro j
    rw [L,← h.kp]; ring
  rw [r,show (∑' j, L q m j*E q j) = 0 from h.euler0 n,v,v,h.mp,
    show (fun j : ℤ => q^j*(q^(-j)*A q j)) = A q by
      funext j; rw [← mul_assoc,← zpow_add₀ h.nz]; simp] at u
  change M q m _ = (q^(m+1)-1+q^(m+1)*q^m)*M q m _
  linear_combination u

private lemma Disk.mrec (h : Disk q) (n : ℕ) :
    M q n (A q) = ((1+q^(n+1))*(1-q^(2*(n+1)+1)))*M q (n+1) (A q) := by
  have v : M q n (A q) =
      (1+q^(n+1)*q^(n+1+1))*M q (n+1) (A q) -
        q^(n+1+1)*M q (n+1) (fun j => q^j*A q j) -
        q^(n+1)*M q (n+1) (fun j => q^(-j)*A q j) := by
    unfold M
    rw [← tsum_mul_left,← tsum_mul_left,← tsum_mul_left,
      ← ((ks ..).mul_left _).tsum_sub ((ks ..).mul_left _),
      ← (((ks ..).mul_left _).sub ((ks ..).mul_left _)).tsum_sub ((ks ..).mul_left _)]
    apply tsum_congr
    intro j
    have kk : K q n j = K q (n+1) j*(1-q^(n+1+1)*q^j)*(1-q^(n+1)*q^(-j)) := by
      rw [h.kp,← zpow_natCast q (n+1),← zpow_add₀ h.nz,← sub_eq_add_neg,
        mul_assoc,mul_comm (Iq q (((n+1:ℕ):ℤ)-j)),← h.ip,
        show ((n+1:ℕ):ℤ)+j=n+j+1 by omega,
        show ((n+1:ℕ):ℤ)-j-1=n-j by omega,K]
    rw [kk,zpow_neg]
    have := zpow_ne_zero j h.nz
    field_simp
    ring
  rw [v,h.mp,h.mm,show 2*(n+1)+1 = (n+1)+(n+1+1) by omega,pow_add q (n+1) (n+1+1)]
  ring

private lemma Disk.pair (h : Disk q) (n : ℕ) :
    qPoch (-q) q n*qPoch q (q^2) (n+1)*M q n (A q) = 1 := by
  induction n with
  | zero =>
    have e : M q 0 (A q) = K q 0 0*A q 0 := by
      apply tsum_eq_single
      intro j hj
      by_cases he : j = -1
      · norm_num [he,A,D,Dp]
      rcases lt_or_ge j (-1) with hj'|hj'
      · simp [K,Iq,show ¬0 ≤ j+1 by omega]
      simp [K,Iq,show ¬j ≤ 0 by omega]
    rw [e]
    have : 1-q ≠ 0 := by simpa using h.fq 0
    simp [A,s,D,Dp,T,K,Iq,qPoch,this]
  | succ n ih =>
    rw [h.mrec] at ih
    rw [ps,ps]
    rw [pow_succ' q (2*(n+1)),pow_mul,pow_succ' q n] at ih
    linear_combination ih

-- A finite half-step of the bilateral Bailey transform.
private def W (q x y : ℂ) (n : ℕ) := (-x)^n*q^(T n)*qPoch y q n
private def Rw (q x y : ℂ) (m n : ℕ) (j : ℤ) :=
  Iq q ((m:ℤ)-n)*W q x y n*K q n j
private def R (q x y : ℂ) (m : ℕ) (j : ℤ) :=
  ∑ n ∈ Finset.range (m+1), Rw q x y m n j

private lemma Disk.rrec (h : Disk q) (e : x*y=q) (m : ℕ) (j : ℤ) :
    (1-q^(m+1+1)*q^j)*(1-q^(m+1)*q^(-j))*R q x y (m+1) j =
      (1-x*q^(m+1))*R q x y m j := by
  let v := q^(m+1)
  let g := fun n : ℕ => v/(q^n)*(1-q^(n+1)*q^j)*(1-q^n*q^(-j))*Rw q x y (m+1) n j
  have p (n : ℕ) :
      (1-q^(m+1+1)*q^j)*(1-v*q^(-j))*Rw q x y (m+1) n j -
        (1-x*v)*Rw q x y m n j = g n - g (n+1) := by
    have ws : W q x y (n+1) = q^(n+1)*(q^(n+1)-x)*W q x y n := by
      unfold W
      rw [ps,pow_succ (-x),Nat.cast_succ,ts,add_assoc,zpow_add₀ h.nz,
        ← Nat.cast_succ,zpow_natCast,pow_succ' q n,← e]
      ring
    have kn : (1-q^(n+1+1)*q^j)*(1-q^(n+1)*q^(-j))*K q (n+1) j = K q n j := by
      rw [mul_comm _ (K ..),← mul_assoc,h.kp,← zpow_natCast q (n+1),
        ← zpow_add₀ h.nz,← sub_eq_add_neg,mul_assoc,
        mul_comm (Iq q (((n+1:ℕ):ℤ)-j)),← h.ip,
        show ((n+1:ℕ):ℤ)+j=n+j+1 by omega,
        show ((n+1:ℕ):ℤ)-j-1=n-j by omega,K]
    have ip : Iq q ((m:ℤ)-n) = (1-v/(q^n))*Iq q (((m+1:ℕ):ℤ)-n) := by
      rw [show (m:ℤ)-n = ((m+1:ℕ):ℤ)-n-1 by omega,h.ip,zpow_sub₀ h.nz,
        zpow_natCast,zpow_natCast]
    have gn : g (n+1) = v*(q^(n+1)-x)*Rw q x y m n j := by
      simp only [g,Rw,show ((m+1:ℕ):ℤ)-((n+1:ℕ):ℤ)=(m:ℤ)-n by omega,ws]
      conv_rhs => rw [← kn]
      have := h.nz
      field_simp
    rw [gn]
    simp only [g,Rw,ip,show q^(m+1+1)=v*q from pow_succ ..,pow_succ q n,zpow_neg]
    have := h.nz
    have := zpow_ne_zero j h.nz
    field_simp
    ring
  have ext : R q x y m j = ∑ n ∈ Finset.range (m+1+1), Rw q x y m n j := by
    rw [Finset.sum_range_succ]; simp [R,Rw,Iq]
  apply sub_eq_zero.mp
  rw [ext,R,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp_rw [show q^(m+1) = v from rfl,p]
  rw [Finset.sum_range_sub']
  have e0 : g 0 = 0 := by
    simp only [g,Rw]
    by_cases hj : j = 0
    · simp [hj]
    by_cases hj' : j = -1
    · simp [hj',h.nz]
    rcases lt_or_ge j (-1) with hl|hl
    · simp [K,Iq,show ¬0 ≤ j+1 by omega]
    simp [K,Iq,show ¬j ≤ 0 by omega]
  rw [e0]
  simp [g,Rw,Iq]

private lemma Disk.row (h : Disk q) (e : x*y=q) (a b : ℤ → ℂ)
    (ab : ∀ n : ℕ, ∀ j : ℤ, j=n ∨ j= -((n:ℤ)+1) →
      W q x y n*a j = qPoch (x*q) q n*b j) (m : ℕ) (j : ℤ) :
    R q x y m j*a j = qPoch (x*q) q m*(K q m j*b j) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hle : (m:ℤ) ≤ j ∨ j ≤ -((m:ℤ)+1)
    · have z (i : ℕ) (hi : (i:ℤ) < j ∨ j < -((i:ℤ)+1)) : K q i j = 0 := by
        rcases hi with he|he
        · simp [K,Iq,he.not_ge]
        simp [K,Iq,show ¬0 ≤ (i:ℤ)+j+1 by omega]
      have u : R q x y m j = W q x y m*K q m j := by
        unfold R
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
          have := Finset.mem_range.mp hi
          rw [Rw,z i (by omega),mul_zero])]
        simp [Rw,Iq,qPoch]
      rw [u,mul_right_comm]
      by_cases hj : j=m ∨ j= -((m:ℤ)+1)
      · rw [ab m j hj]; ring
      rw [z m (by omega)]; ring
    cases m with
    | zero => omega
    | succ m =>
      let v := (1-q^(m+1+1)*q^j)*(1-q^(m+1)*q^(-j))
      have vn : v ≠ 0 := by
        have ne (i : ℤ) (hi : 0 < i) : 1-q^i ≠ 0 := by
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = ((n+1:ℕ):ℤ) := ⟨(i-1).toNat,by omega⟩
          rw [zpow_natCast]; exact h.fq _
        unfold v
        rw [← zpow_natCast,← zpow_natCast q (m+1),← zpow_add₀ h.nz,← zpow_add₀ h.nz]
        exact mul_ne_zero (ne _ (by omega)) (ne _ (by omega))
      have vk : v*K q (m+1) j = K q m j := by
        unfold v
        rw [mul_comm _ (K ..),← mul_assoc,h.kp,← zpow_natCast q (m+1),
          ← zpow_add₀ h.nz,← sub_eq_add_neg,mul_assoc,
          mul_comm (Iq q (((m+1:ℕ):ℤ)-j)),← h.ip,
          show ((m+1:ℕ):ℤ)+j=m+j+1 by omega,
          show ((m+1:ℕ):ℤ)-j-1=m-j by omega,K]
      apply mul_left_cancel₀ vn
      have er : v*R q x y (m+1) j = _ := h.rrec e m j
      rw [← mul_assoc,er,mul_assoc,ih m (by omega),ps,← vk,pow_succ' q m]
      ring

private lemma Disk.klim (h : Disk q) (i : ℤ) :
    Tendsto (fun n : ℕ => Iq q (n+i)) atTop (𝓝 (J q)⁻¹) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℤ)+i).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+i.natAbs)] with n hn using by omega
  refine (h.ilim.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  simp [show 0 ≤ (n : ℤ)+i by omega]

private lemma Disk.ml (h : Disk q) {a : ℤ → ℂ} (ha : Summable a) :
    Tendsto (fun n => M q n a) atTop (𝓝 ((J q)⁻¹*(J q)⁻¹*∑' j, a j)) := by
  obtain ⟨B,hB,hb⟩ := h.ib
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (ha.norm.mul_left (B*B)) (fun j => ?_) ?_
  · simpa only [K,sub_eq_add_neg,add_assoc] using
      (((h.klim (j+1)).mul (h.klim (-j))).mul_const (a j))
  exact Eventually.of_forall fun n j => by
    simp only [K,norm_mul]
    gcongr <;> apply hb

private lemma Disk.bailey (h : Disk q) (e : x*y=q) (a b : ℤ → ℂ) (f : ℕ → ℂ)
    (ab : ∀ n : ℕ, ∀ j : ℤ, j=n ∨ j= -((n:ℤ)+1) →
      W q x y n*a j = qPoch (x*q) q n*b j)
    (af : ∀ n, W q x y n*M q n a = f n) (hf : Summable f) (hb : Summable b) :
    J q*(∑' n, f n) = P (x*q) q*(∑' j, b j) := by
  let u := fun m n : ℕ => Iq q ((m:ℤ)-n)*f n
  have fin (m : ℕ) : (∑' n, u m n) = qPoch (x*q) q m*M q m b := by
    rw [tsum_eq_sum (s := Finset.range (m+1)) (fun n hn => by
      simp only [Finset.mem_range] at hn
      simp [u,Iq,show ¬n ≤ m by omega])]
    have v (n) : u m n = ∑' j, Iq q ((m:ℤ)-n)*W q x y n*(K q n j*a j) := by
      rw [tsum_mul_left,mul_assoc]; exact congrArg (_ * ·) (af n).symm
    simp_rw [v]
    rw [← Summable.tsum_finsetSum (fun n _ => (ks ..).mul_left _), M, ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [← h.row e a b ab, R,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    unfold Rw
    ring
  obtain ⟨B,_,hb'⟩ := h.ib
  have l : Tendsto (fun m => ∑' n, u m n) atTop (𝓝 ((J q)⁻¹*∑' n, f n)) := by
    rw [← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence (hf.norm.mul_left B)
      (fun n => (h.klim (-(n:ℤ))).mul_const _) (Eventually.of_forall fun m n => ?_)
    rw [show u m n = _ from rfl,norm_mul]
    gcongr; apply hb'
  simp_rw [fin] at l
  have r := tendsto_nhds_unique l ((h.plim _).mul (h.ml hb))
  have := h.jnz
  field_simp at r
  exact r

private def G (q : ℂ) (a b c j : ℤ) := q^(a*j^2+b*j+c)
private lemma Disk.gs (h : Disk q) (a b c : ℤ) (ha : 0 < a) :
    Summable (G q a b c) := by
  apply Summable.of_norm
  simpa [G,norm_zpow] using h.gauss a b c ha

private lemma Disk.ds (h : Disk q) {f : ℤ → ℂ} (hf : Summable f) :
    Summable fun j => f j*D q j := by
  obtain ⟨B,_,hb⟩ := h.db
  apply (hf.norm.mul_right B).of_norm_bounded
  intro j
  rw [norm_mul]
  gcongr; apply hb

private lemma signs {f : ℤ → ℂ} (hf : Summable f) (a : ℤ → ℤ) :
    Summable fun j => s (a j)*f j := by
  apply Summable.of_norm
  simpa only [norm_mul,ns,one_mul] using hf.norm

private lemma Disk.psum (h : Disk q) (hx : ‖x‖ < 1) (r : ℕ → ℕ)
    {f : ℕ → ℂ} (hf : Summable f) : Summable fun n => f n/qPoch x q (r n) := by
  obtain ⟨B,hb⟩ := ((h.plim x).inv₀ (h.pnz hx)).norm.bddAbove_range
  apply (hf.norm.mul_right B).of_norm_bounded
  intro n
  rw [div_eq_mul_inv,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb ⟨r n,rfl⟩) (norm_nonneg _)

private lemma Disk.tris (h : Disk q) :
    Summable fun n : ℕ => q^(n*(n+1)/2) := by
  apply (summable_geometric_of_lt_one (norm_nonneg q) h.lt).of_norm_bounded
  intro n
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) h.lt.le (Nat.le_div_iff_mul_le (by decide) |>.mpr
    (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]))

private def F (q : ℂ) (a : ℤ) (j : ℤ) := s j*q^(j^2+a*j)*D q j

private lemma Disk.fs (h : Disk q) (a : ℤ) : Summable (F q a) := by
  apply h.ds
  simpa [G] using signs (h.gs 1 a 0 (by decide)) id

private lemma Disk.phi (h : Disk q) :
    J q*mockPhi10 q = P (-q) q*(∑' j, F q 1 j) := by
  rw [show -q = (-1)*q by ring]
  unfold mockPhi10
  refine h.bailey (x := -1) (y := -q) (by ring) (A q) _ _ ?_ ?_
    ((h.pow (by decide : 0 < 2)).psum h.lt _ h.tris) (h.fs _)
  · intro n j hj
    have e : T n = T j := by rcases hj with rfl|rfl <;> simp [T]; ring_nf
    simp only [W,F,A,neg_neg,one_pow,neg_one_mul,e]
    rw [show j^2+1*j=T j+T j by linarith [t2 j],zpow_add₀ h.nz]
    ring
  intro n
  have hn : qPoch q (q^2) (n+1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (h.pow (by decide : 0 < 2)).fac h.lt i
  rw [W,tc,zpow_natCast]
  apply (eq_div_iff hn).mpr
  rw [neg_neg,one_pow]
  linear_combination q^(n*(n+1)/2)*h.pair n

private lemma Disk.psi (h : Disk q) :
    J q*mockPsi10 q = P (-q) q*(∑' j, q*F q 2 j) := by
  rw [show -q = (-1)*q by ring]
  unfold mockPsi10
  refine h.bailey (x := -1) (y := -q) (by ring) (fun j => q*(q^j*A q j)) _ _ ?_ ?_
    ((h.pow (by decide : 0 < 2)).psum h.lt _ ((summable_nat_add_iff 1).mpr h.tris))
    ((h.fs _).mul_left _)
  · intro n j hj
    have e : T n = T j := by rcases hj with rfl|rfl <;> simp [T]; ring_nf
    simp only [W,F,A,neg_neg,one_pow,neg_one_mul,e]
    rw [show j^2+2*j=T j+T j+j by linarith [t2 j],zpow_add₀ h.nz,zpow_add₀ h.nz]
    ring
  intro n
  have hn : qPoch q (q^2) (n+1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (h.pow (by decide : 0 < 2)).fac h.lt i
  have ep : (n+1)*(n+2)/2 = n*(n+1)/2+n+1 := by
    have ee := ts n
    rw [← Nat.cast_succ,tc,tc] at ee
    exact_mod_cast ee
  have em : M q n (fun j => q*(q^j*A q j)) = q*M q n (fun j => q^j*A q j) := by
    unfold M
    simp_rw [mul_left_comm (K q n _) q,tsum_mul_left]
  rw [W,tc,zpow_natCast,em,h.mp,ep,pow_succ,pow_add,neg_neg,one_pow]
  apply (eq_div_iff hn).mpr
  linear_combination q^(n*(n+1)/2)*q^n*q*h.pair n

private lemma Disk.first (h : Disk q) (a : ℂ) : P a q = (1-a)*P (a*q) q := by
  refine tendsto_nhds_unique ((h.plim a).comp (tendsto_add_atTop_nat 1))
    (((h.plim (a*q)).const_mul (1-a)).congr' (Eventually.of_forall fun n => ?_))
  change (1-a)*qPoch (a*q) q n = qPoch a q (n+1)
  unfold qPoch
  rw [Finset.prod_range_succ']
  simp [pow_succ',mul_assoc,mul_comm,mul_left_comm]

private lemma pochOdd (q : ℂ) (n : ℕ) :
    qPoch (-q) q (2*n+1)*qPoch q (q^2) (n+1) =
      qPoch (-(q^2)) (q^2) n*qPoch (q^2) ((q^2)^2) (n+1) := by
  induction n with
  | zero => simp [qPoch]; ring
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,ps,ps,ps q _ (n+1),ps (-(q^2)) _ n,
      ps (q^2) _ (n+1),pow_succ q (2*n+1),pow_succ q (2*n),pow_mul,pow_succ (q^2) n,
      pow_succ ((q^2)^2) n,pow_right_comm (q^2) 2 n]
    linear_combination (1+q^2*(q^2)^n)*(1-q^2*((q^2)^n)^2*q^4)*ih

private lemma pochShift (q : ℂ) (n : ℕ) :
    qPoch q (q^2) n*(1-q*(q^2)^n) = (1-q)*qPoch (q*q^2) (q^2) n := by
  rw [← ps,qPoch,Finset.prod_range_succ']
  simp [qPoch,pow_succ',mul_assoc,mul_comm]

private lemma Disk.chi (h : Disk q) :
    J (q^2)*mockChi10 q = P q (q^2)*(∑' j : ℤ, q*G q 2 3 0 j*D (q^2) j) := by
  have g := h.pow (by decide : 0 < 2)
  rw [g.first,mul_comm (1-q),mul_assoc,← tsum_mul_left]
  unfold mockChi10
  have hf : Summable fun n : ℕ => (-1:ℂ)^n*q^((n+1)^2) := by
    apply (summable_geometric_of_lt_one (norm_nonneg q) h.lt).of_norm_bounded
    intro n
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) h.lt.le (by nlinarith)
  have hb := g.ds ((h.gs 2 3 0 (by decide)).mul_left q)
  refine g.bailey (x := q) (y := q) (by ring)
    (fun j => q*((1-q*(q^2)^j)*A (q^2) j)) _ _ ?_ ?_
    (h.psum h.neg.lt _ hf) (hb.mul_left _)
  · intro n j hj
    have rel : (-q)^n*(1-q*(q^2)^j) = (-q)^j*(1-q*(q^2)^n) := by
      rcases hj with rfl|rfl
      · rw [zpow_natCast,zpow_natCast]
      rw [zpow_neg,zpow_neg,← Nat.cast_succ,zpow_natCast,zpow_natCast,
        pow_succ (q^2) n,pow_succ (-q) n,← neg_sq q,pow_right_comm (-q) 2 n,neg_sq q]
      generalize (-q)^n = z
      by_cases hz : z = 0
      · simp [hz]
      have := h.nz
      field_simp
      ring
    have e : T n = T j := by
      rcases hj with rfl|rfl
      · rfl
      linarith [t2 n,t2 (-((n:ℤ)+1))]
    have u : (-q)^j*(q^2)^(T j)*(s j*(q^2)^(T j)) = G q 2 3 0 j := by
      rw [show -q = (-1)*q by ring,mul_zpow,show (-1:ℂ)^j = s j from rfl,zp,G,
        show 2*j^2+3*j+0 = j+(2:ℕ)*T j+(2:ℕ)*T j by push_cast; linarith [t2 j],
        zpow_add₀ h.nz,zpow_add₀ h.nz]
      linear_combination q^j*(q^((2:ℕ)*T j))^2*sqs j
    rw [W,e,A,← u]
    linear_combination q*((q^2)^(T j))^2*s j*D (q^2) j*
      (qPoch q (q^2) n*rel+(-q)^j*pochShift q n)
  intro n
  have em : M (q^2) n (fun j => q*((1-q*(q^2)^j)*A (q^2) j)) =
      q*((1-q*(q^2)^n)*M (q^2) n (A (q^2))) := by
    rw [sub_mul,one_mul,mul_assoc q ((q^2)^n),← g.mp]
    unfold M
    rw [← tsum_mul_left,← (ks ..).tsum_sub ((ks ..).mul_left _),← tsum_mul_left]
    apply tsum_congr
    intro j; ring
  have hn : qPoch (-q) q (2*n+1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => h.fac h.neg.lt i
  have tp : (q^2)^(T n) = q^(n*(n+1)) := by
    rw [zp]; push_cast; rw [t2,← Nat.cast_succ,← Nat.cast_mul,zpow_natCast]
  have ee := g.pair n
  rw [← pochOdd,ps q] at ee
  rw [W,em,tp,neg_pow,show (n+1)^2 = n+n*(n+1)+1 by ring,pow_succ q (n+n*(n+1)),pow_add q n]
  apply (eq_div_iff hn).mpr
  linear_combination (-1:ℂ)^n*q^n*q^(n*(n+1))*q*ee

-- Finite Jacobi product, via adjacent moments of the symmetric kernel.
private def N (q : ℂ) (n : ℕ) (a : ℤ → ℂ) := ∑' j, L q n j*a j

private lemma nneg (q : ℂ) (n : ℕ) (a : ℤ → ℂ) : N q n (fun j => a (-j)) = N q n a := by
  unfold N
  simpa only [Equiv.neg_apply,ln'] using
    (Equiv.neg ℤ).tsum_eq (fun j => L q n j*a j)

private lemma Disk.nstep (h : Disk q) (n : ℕ) (a : ℤ → ℂ) :
    N q n a = (1+(q^(n+1))^2)*N q (n+1) a - q^(n+1)*
      (N q (n+1) (fun j => q^j*a j) + N q (n+1) (fun j => q^(-j)*a j)) := by
  unfold N
  rw [← (ls ..).tsum_add (ls ..), ← tsum_mul_left, ← tsum_mul_left,
    ← ((ls ..).mul_left _).tsum_sub (((ls ..).add (ls ..)).mul_left _)]
  apply tsum_congr
  intro j
  have ht : q^j*q^(-j) = 1 := by rw [← zpow_add₀ h.nz]; simp
  have step : L q n j = L q (n+1) j*((1-q^(n+1)*q^j)*(1-q^(n+1)*q^(-j))) := by
    unfold L
    rw [show (n:ℤ)+j = ((n+1:ℕ):ℤ)+j-1 by omega,
      show (n:ℤ)-j = ((n+1:ℕ):ℤ)-j-1 by omega, h.ip, h.ip,
      sub_eq_add_neg _ j, zpow_add₀ h.nz, zpow_add₀ h.nz, zpow_natCast]
    ring
  rw [step]
  linear_combination L q (n+1) j * (q^(n+1))^2 * a j * ht

private lemma Disk.nratio (h : Disk q) (xy : x*y=q) (n : ℕ)
    (a : ℤ → ℂ) (ha : ∀ j, a (j+1) = -(x*q^j)*a j) :
    q*(1-y*q^n)*N q (n+1) (fun j => q^j*a j) =
      (q^2*q^n-y)*N q (n+1) a := by
  have e : N q (n+1) a - q^(n+1)*N q (n+1) (fun j => q^j*a j) =
      x*q^(n+1)*N q (n+1) a - x*N q (n+1) (fun j => q^j*a j) := by
    unfold N
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (ls ..).tsum_sub ((ls ..).mul_left _),
      ← ((ls ..).mul_left _).tsum_sub ((ls ..).mul_left _),
      ← (Equiv.addRight (1:ℤ)).tsum_eq]
    apply tsum_congr
    intro j
    have shift (m : ℕ) : L q m (j+1)*(1-q^m*q^(j+1)) = L q m j*(1-q^m*q^(-j)) := by
      rw [← zpow_natCast, ← zpow_add₀ h.nz, ← zpow_add₀ h.nz]
      unfold L
      rw [mul_right_comm, mul_comm (Iq q ((m:ℤ)+(j+1))), ← h.ip,
        show (m:ℤ)+(j+1)-1 = (m:ℤ)+j by ring, mul_assoc, mul_comm (Iq q ((m:ℤ)-j)),
        ← sub_eq_add_neg, ← h.ip, show (m:ℤ)-(j+1) = (m:ℤ)-j-1 by ring]
    simp only [Equiv.coe_addRight,ha]
    have hu : q^j*q^(-j)=1 := by rw [← zpow_add₀ h.nz]; simp
    linear_combination -(x*q^j)*a j*shift (n+1) + x*q^(n+1)*L q (n+1) j*a j*hu
  rw [pow_succ] at e
  linear_combination y*e - (N q (n+1) (fun j => q^j*a j) - q*q^n*N q (n+1) a)*xy

private lemma Disk.triple (h : Disk q) (xy : x*y=q)
    (a : ℤ → ℂ) (ha : ∀ j, a (j+1) = -(x*q^j)*a j) (h0 : a 0 = 1)
    (hs : Summable a) : ∑' j, a j = J q*P x q*P y q := by
  have rev (j : ℤ) : a (-(j+1)) = -(y*q^j)*a (-j) := by
    have e := ha (-(j+1))
    rw [show -(j+1)+1 = -j by ring, zpow_neg, zpow_add₀ h.nz, zpow_one] at e
    rw [e]
    have := zpow_ne_zero j h.nz
    rw [show y = q/x from (eq_div_iff (left_ne_zero_of_mul (xy ▸ h.nz : x*y ≠ 0))).mpr
      (by rw [mul_comm,xy])]
    have hx : x ≠ 0 := left_ne_zero_of_mul (xy.trans_ne h.nz)
    have := h.nz
    field_simp
  have fin (n : ℕ) : qPoch q q (2*n)*N q n a = qPoch x q n*qPoch y q n := by
    induction n with
    | zero =>
      unfold N
      rw [tsum_eq_single 0]
      · simp [L,Iq,h0,qPoch]
      intro j hj
      rcases hj.lt_or_gt with h|h <;> simp [L,Iq,h.not_ge]
    | succ n ih =>
      have e := h.nratio xy n a ha
      have d := h.nratio ((mul_comm y x).trans xy) n (fun j => a (-j)) rev
      rw [nneg, show N q (n+1) (fun j => q^j*a (-j)) = N q (n+1) (fun j => q^(-j)*a j) by
        simpa using nneg q (n+1) (fun j => q^(-j)*a j)] at d
      have k := h.nstep n a
      rw [pow_succ] at k
      have l : (1-q*(q^n)^2)*(1-q^2*(q^n)^2)*N q (n+1) a =
          (1-x*q^n)*(1-y*q^n)*N q n a := by
        linear_combination -(1-x*q^n)*(1-y*q^n)*k + q^n*(1-x*q^n)*e + q^n*(1-y*q^n)*d +
          ((q^n)^2-q^2*(q^n)^4)*N q (n+1) a*xy
      rw [Nat.mul_succ,ps,ps,ps,ps,pow_succ, pow_mul' q 2 n]
      linear_combination qPoch q q (2*n)*l + (1-x*q^n)*(1-y*q^n)*ih
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i; omega) tendsto_id
  have nl : Tendsto (fun n => N q n a) atTop (𝓝 ((J q)⁻¹*(J q)⁻¹*∑' j, a j)) := by
    obtain ⟨B,hB,hb⟩ := h.ib
    rw [← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence (hs.norm.mul_left (B*B)) (fun j => ?_) ?_
    · simpa only [L,sub_eq_add_neg] using
        (((h.klim j).mul (h.klim (-j))).mul_const (a j))
    exact Eventually.of_forall fun n j => by
      simp only [L,norm_mul]
      gcongr <;> apply hb
  have hl := tendsto_nhds_unique (((h.plim q).comp ht).mul nl)
    (((h.plim x).mul (h.plim y)).congr' (Eventually.of_forall fun n => (fin n).symm))
  change J q * _ = _ at hl
  rw [mul_assoc, ← hl]
  have := h.jnz
  field_simp

private def cv (a b : ℤ → ℂ) (k : ℤ) := ∑' j, a j*b (k-j)
private def ev (a : ℤ → ℂ) (x : ℂ) := ∑' j, a j*x^j
private def ok (a : ℤ → ℂ) (x : ℂ) := Summable fun j => a j*x^j

private lemma unitOk {a : ℤ → ℂ} (ha : Summable a) (hx : ‖x‖ = 1) : ok a x := by
  unfold ok
  apply Summable.of_norm
  simpa only [norm_mul,norm_zpow,hx,one_zpow,mul_one] using ha.norm

private lemma convolution {a b : ℤ → ℂ} (ha : ok a x) (hb : ok b x) (hx : x ≠ 0) :
    ok (cv a b) x ∧ ev a x*ev b x = ev (cv a b) x := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p => (p.2,p.1-p.2),fun p => (p.1+p.2,p.1),
      by rintro ⟨i,j⟩; simp, by rintro ⟨i,j⟩; simp⟩
  let f := fun p : ℤ × ℤ => a p.1*x^p.1*(b p.2*x^p.2)
  unfold ok at ha hb
  have hs := summable_mul_of_summable_norm (f := fun j => a j*x^j) (g := fun j => b j*x^j)
    ha.norm hb.norm
  change Summable f at hs
  have h' := hs.comp_injective e.injective
  have key (k : ℤ) : cv a b k*x^k = ∑' j, (f ∘ e) (k,j) := by
    rw [cv,← tsum_mul_right]
    apply tsum_congr
    intro j
    change _ = a j*x^j*(b (k-j)*x^(k-j))
    rw [zpow_sub₀ hx]
    have := zpow_ne_zero j hx
    field_simp
  unfold ok ev
  simp_rw [key]
  refine ⟨h'.prod,?_⟩
  rw [Summable.tsum_mul_tsum ha hb hs,← h'.tsum_prod]
  exact (e.tsum_eq f).symm

private lemma doubled {f : ℤ → ℂ} (hf : Summable f) :
    ∑' j, f j = (∑' i : ℤ, f (2*i)) + ∑' i : ℤ, f (2*i+1) := by
  let e : ℤ ⊕ ℤ ≃ ℤ :=
    ⟨Sum.elim (fun i => 2*i) (fun i => 2*i+1),
      fun i => if i%2=0 then .inl (i/2) else .inr (i/2),
      by rintro (i|i) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
           grind,
      by intro i; dsimp only; split_ifs <;> simp <;> omega⟩
  rw [← e.tsum_eq f]
  exact Summable.tsum_sum (f := f ∘ e) ((hf.comp_injective e.injective).comp_injective Sum.inl_injective)
    ((hf.comp_injective e.injective).comp_injective Sum.inr_injective)

private lemma Disk.es (h : Disk q) : Summable (E q) := by
  apply (h.geo.mul_left (‖q‖^(-2:ℤ))).of_norm_bounded
  intro j
  rw [E,norm_mul,ns,one_mul,norm_zpow,← zpow_add₀ h.pos.ne']
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  rcases le_total 0 j with hj|hj
  · rw [abs_of_nonneg hj]; nlinarith [t2 (-j),sq_nonneg (j-2)]
  rw [abs_of_nonpos hj]; nlinarith [t2 (-j),sq_nonneg (j+1)]

private lemma Disk.asum (h : Disk q) : Summable (A q) := by
  apply h.ds
  simpa [Function.comp_def,E,sn] using h.es.comp_injective (Equiv.neg ℤ).injective

private lemma Disk.eev (h : Disk q) (xy : x*y=q) (hx : ok (E q) x) :
    ev (E q) x = J q*P x q*P y q := by
  have nx := left_ne_zero_of_mul (xy.trans_ne h.nz)
  refine h.triple xy _ ?_ ?_ hx
  · intro j
    rw [E,E,ss,show T (-(j+1)) = T (-j)+j by linarith [t2 (-(j+1)),t2 (-j)],
      zpow_add₀ h.nz,zpow_add₀ nx,zpow_one]
    ring
  simp [E,T,s]

private def V (q : ℂ) := cv (E q) (D q)
private lemma Disk.vs (h : Disk q) (k : ℤ) : Summable fun j => E q j*D q (k-j) := by
  obtain ⟨B,_,hb⟩ := h.db
  apply (h.es.norm.mul_right B).of_norm_bounded
  intro j
  rw [norm_mul]
  gcongr; apply hb

private lemma Disk.vstep (h : Disk q) (k : ℤ) : V q (k+3) = -q^(k+1)*V q k := by
  have z : (∑' j, E q j) = 0 := by
    apply cancel _ 1
    intro j
    rw [E,E,show 1-j = -j+1 by ring,ss,sn,
      show T (-(-j+1))=T (-j) by linarith [t2 (-(-j+1)),t2 (-j)]]
    ring
  unfold V cv
  conv_lhs => rw [← (Equiv.addRight (1:ℤ)).tsum_eq]
  rw [← tsum_mul_left]
  have t : (∑' j : ℤ, E q (j+1)*2) = 0 := by
    rw [tsum_mul_right,show (∑' j : ℤ, E q (j+1)) = ∑' j, E q j from
      (Equiv.addRight (1:ℤ)).tsum_eq (E q),z,zero_mul]
  conv_rhs => rw [← zero_add (∑' j : ℤ, -q^(k+1)*(E q j*D q (k-j))),← t]
  have he : Summable fun j : ℤ => E q (j+1) := h.es.comp_injective (Equiv.addRight (1:ℤ)).injective
  rw [← (he.mul_right _).tsum_add ((h.vs k).mul_left _)]
  apply tsum_congr
  intro j
  simp only [Equiv.coe_addRight,show k+3-(j+1)=k-j+2 by ring,h.dd]
  have r : E q (j+1)*q^(k-j+1) = -q^(k+1)*E q j := by
    rw [E,E,ss,neg_mul,neg_mul,mul_assoc,← zpow_add₀ h.nz,neg_mul,mul_left_comm (q^(_ : ℤ)),
      ← zpow_add₀ h.nz,show T (-(j+1))+(k-j+1)=k+1+T (-j) by linarith [t2 (-(j+1)),t2 (-j)]]
  linear_combination D q (k-j)*r

private lemma Disk.split (h : Disk q) (a : ℂ) :
    P a q = P a (q^2)*P (a*q) (q^2) := by
  have g := h.pow (by decide : 0 < 2)
  have u (n : ℕ) : qPoch a q (2*n) = qPoch a (q^2) n*qPoch (a*q) (q^2) n := by
    induction n with
    | zero => simp [qPoch]
    | succ n ih =>
      rw [Nat.mul_succ,ps,ps,ps,ps,ih,pow_succ q (2*n),pow_mul]
      ring
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i; omega) tendsto_id
  exact tendsto_nhds_unique ((h.plim a).comp ht)
    (((g.plim a).mul (g.plim _)).congr' (Eventually.of_forall fun n => (u n).symm))

private lemma Disk.pm2 (h : Disk q) (a : ℂ) :
    P a q*P (-a) q = P (a^2) (q^2) := by
  rw [P,P,← (h.pm a).tprod_mul (h.pm (-a)), P]
  apply tprod_congr
  intro i
  rw [pow_right_comm]
  ring

private lemma Disk.js (h : Disk q) : J q = P q (q^2)*J (q^2) := by
  unfold J; rw [h.split, sq q]

private lemma Disk.jneg (h : Disk q) : J q*P (-q) q = J (q^2) := h.pm2 q

private lemma Disk.j3 (h : Disk q) : J q = J (q^3)*P q (q^3)*P (q^2) (q^3) := by
  have g := h.pow (by decide : 0 < 3)
  have u (n : ℕ) : qPoch q q (3*n) =
      qPoch (q^3) (q^3) n*qPoch q (q^3) n*qPoch (q^2) (q^3) n := by
    induction n with
    | zero => simp [qPoch]
    | succ n ih =>
      rw [Nat.mul_succ,ps,ps,ps,ps,ps,ps,ih,pow_succ q (3*n+1),pow_succ q (3*n),pow_mul]
      ring
  have ht : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 3*i; omega) tendsto_id
  exact tendsto_nhds_unique ((h.plim q).comp ht)
    ((((g.plim _).mul (g.plim _)).mul (g.plim _)).congr' (Eventually.of_forall fun n => (u n).symm))

private def pent (q : ℂ) (n : ℤ) := s n*q^(3*T n-2*n)
private lemma Disk.pents (h : Disk q) : Summable (pent q) := by
  apply (h.geo.mul_left (‖q‖^(-2:ℤ))).of_norm_bounded
  intro j
  rw [pent,norm_mul,ns,one_mul,norm_zpow,← zpow_add₀ h.pos.ne']
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  rcases le_total 0 j with hj|hj
  · rw [abs_of_nonneg hj]; nlinarith [t2 j,sq_nonneg (j-1)]
  rw [abs_of_nonpos hj]; nlinarith [t2 j,sq_nonneg (j+1)]

private lemma Disk.pentSum (h : Disk q) : ∑' j, pent q j = J q := by
  rw [h.j3]
  apply (h.pow (by decide : 0 < 3)).triple (by ring) _ _ _ h.pents
  · intro j
    rw [pent,pent,ss,zp,neg_mul,neg_mul,mul_left_comm _ (s j),
      ← zpow_add_one₀ h.nz _ |>.trans (mul_comm _ _),← zpow_add₀ h.nz,ts]
    push_cast
    ring_nf
  simp [pent,s,T]

private lemma Disk.vzero (h : Disk q) : V q 0 = J q^2 := by
  have g := h.pow (by decide : 0 < 2)
  have l := tendsto_nhds_unique
    ((((h.plim (-q)).mul ((g.plim q).comp (tendsto_add_atTop_nat 1))).mul (h.ml h.asum)))
    (tendsto_const_nhds (x := (1:ℂ)) |>.congr' (Eventually.of_forall fun n => (h.pair n).symm))
  have e : V q 0 = ∑' j, A q j := by
    unfold V cv
    rw [← (Equiv.neg ℤ).tsum_eq (A q)]
    simp [A,E,sn]
  rw [e]
  have p : P (-q) q*P q (q^2) = 1 := by
    apply mul_left_cancel₀ h.jnz
    rw [← mul_assoc,h.jneg,mul_one,mul_comm,← h.js]
  rw [p,one_mul] at l
  have := h.jnz
  field_simp at l
  exact l

private lemma Disk.vsym (h : Disk q) (k : ℤ) : V q (1-k) = V q k := by
  have en (j : ℤ) : E q (1-j) = -E q j := by
    rw [E,E,show 1-j = -j+1 by ring,ss,sn,
      show T (-(-j+1))=T (-j) by linarith [t2 (-(-j+1)),t2 (-j)]]
    ring
  have z := cancel _ 1 en
  unfold V cv
  conv_lhs => rw [← (Equiv.subLeft (1:ℤ)).tsum_eq]
  conv_rhs => rw [← sub_zero (∑' j, E q j * D q (k-j)),← mul_zero (2:ℂ),← z,
    ← tsum_mul_left,← (h.vs _).tsum_sub (h.es.mul_left _)]
  apply tsum_congr
  intro j
  rw [Equiv.subLeft_apply,en,show 1-k-(1-j)= -(k-j) by ring,dn]
  ring

private lemma biInd {p : ℤ → Prop} (z : p 0) (f : ∀ j, p (j+1) ↔ p j) (j : ℤ) : p j := by
  induction j using Int.induction_on with
  | zero => exact z
  | succ i ih => exact (f _).mpr ih
  | pred i ih => exact (f _).mp (by simpa using ih)

private lemma Disk.v3 (h : Disk q) (j : ℤ) : V q (3*j) = J q^2*pent q j := by
  refine biInd (p := fun i => V q (3*i) = J q^2*pent q i) ?_ ?_ j
  · simp [h.vzero,pent,s,T]
  intro i
  have pe : pent q (i+1) = -q^(3*i+1)*pent q i := by
    rw [pent,pent,ss,neg_mul,neg_mul,mul_left_comm _ (s i),← zpow_add₀ h.nz,ts]
    ring_nf
  rw [mul_add,mul_one,h.vstep,pe,mul_left_comm (J q^2)]
  exact mul_right_inj' (neg_ne_zero.mpr (zpow_ne_zero _ h.nz))

private lemma Disk.v2 (h : Disk q) (j : ℤ) : V q (3*j+2) = 0 := by
  refine biInd (p := fun i => V q (3*i+2) = 0) ?_ ?_ j
  · have e := h.vstep (-1)
    have v := h.vsym (-1)
    norm_num at e v ⊢
    linear_combination (e+v)/2
  intro i
  rw [show 3*(i+1)+2=3*i+2+3 by ring,h.vstep]
  simp [zpow_ne_zero _ h.nz]

private lemma thirds (f : ℤ → ℂ) (z : ∀ i, f (3*i+2) = 0)
    (u : Summable fun i : ℤ => f (3*i)) (v : Summable fun i : ℤ => f (1-3*i)) :
    HasSum f ((∑' i : ℤ, f (3*i))+(∑' i : ℤ, f (1-3*i))) := by
  let e : (ℤ ⊕ ℤ) ⊕ ℤ ≃ ℤ :=
    ⟨Sum.elim (Sum.elim (fun i => 3*i) (fun i => 1-3*i)) (fun i => 3*i+2),
      fun i => if i%3=0 then .inl (.inl (i/3)) else if i%3=1 then .inl (.inr (-(i/3)))
        else .inr (i/3),
      by rintro ((i|i)|i) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
           grind,
      by intro i; dsimp only; split_ifs <;> simp <;> omega⟩
  rw [← e.hasSum_iff,← add_zero ((∑' i : ℤ, f (3*i))+(∑' i : ℤ, f (1-3*i)))]
  apply HasSum.sum
  · exact HasSum.sum u.hasSum v.hasSum
  change HasSum (fun i => f (3*i+2)) 0
  simp_rw [z]
  exact hasSum_zero

private lemma Disk.vsum (h : Disk q) : HasSum (V q) (2*J q^3) := by
  have u (i : ℤ) : V q (1-3*i) = J q^2*pent q i := by rw [h.vsym,h.v3]
  have l := thirds (V q) h.v2 (by simp_rw [h.v3]; exact h.pents.mul_left _)
    (by simp_rw [u]; exact h.pents.mul_left _)
  simp_rw [h.v3,u,tsum_mul_left,h.pentSum] at l
  convert l using 1
  ring

private def B (q : ℂ) := cv (V q) (E q)

private lemma Disk.bzero (h : Disk q) : B q 0 = J q^3 := by
  let f := fun i : ℤ => V q i*E q (0-i)
  have u (i : ℤ) : f (3*i) = J q^2*pent q (-2*i) := by
    unfold f
    rw [h.v3,E,zero_sub,sn,neg_neg,pent,pent,show s (-2*i) = 1 by
      rw [neg_mul,sn,s2]]
    have hh : s (3*i)=s i := by rw [show 3*i=2*i+i by ring,sa,s2,one_mul]
    rw [hh,show 3*T (-2*i)-2*(-2*i)=3*T i-2*i+T (3*i) by
      linarith [t2 (-2*i),t2 i,t2 (3*i)],zpow_add₀ h.nz]
    linear_combination J q^2*q^(3*T i-2*i)*q^(T (3*i))*sqs i
  have v (i : ℤ) : f (1-3*i) = J q^2*pent q (2*(-i)+1) := by
    unfold f
    rw [h.vsym,h.v3,E,zero_sub,sn,neg_neg,pent,pent,ss,s2,
      show s (1-3*i) = -s i by
        rw [show 1-3*i= -(2*i+i)+1 by ring,ss,sn,sa,s2,one_mul],
      show 3*T (2*(-i)+1)-2*(2*(-i)+1)=3*T i-2*i+T (1-3*i) by
        linarith [t2 (2*(-i)+1),t2 i,t2 (1-3*i)],zpow_add₀ h.nz]
    linear_combination -J q^2*q^(3*T i-2*i)*q^(T (1-3*i))*sqs i
  have hs := thirds f (fun i => by simp [f,h.v2])
    (by simp_rw [u]; exact (h.pents.comp_injective (i := fun i : ℤ => -2*i)
      (by intro i j h; dsimp at h; omega)).mul_left _)
    (by simp_rw [v]; exact (h.pents.comp_injective (i := fun i : ℤ => 2*(-i)+1)
      (by intro i j h; dsimp at h; omega)).mul_left _)
  change (∑' j, f j) = _
  rw [hs.tsum_eq]
  simp_rw [u,v,tsum_mul_left]
  have ne : ∑' i : ℤ, pent q (-2*i) = ∑' i : ℤ, pent q (2*i) := by
    simpa using (Equiv.neg ℤ).tsum_eq (fun i => pent q (2*i))
  have no : ∑' i : ℤ, pent q (2*(-i)+1) = ∑' i : ℤ, pent q (2*i+1) :=
    (Equiv.neg ℤ).tsum_eq (fun i => pent q (2*i+1))
  rw [ne,no,← mul_add,← doubled h.pents,h.pentSum]
  ring

private lemma Disk.bsym (h : Disk q) (k : ℤ) : B q (2-k) = -B q k := by
  unfold B cv
  rw [← (Equiv.subLeft (1:ℤ)).tsum_eq,← tsum_neg]
  apply tsum_congr
  intro j
  rw [Equiv.subLeft_apply,h.vsym,E,E,
    show 2-k-(1-j)= -(k-j)+1 by ring,ss,sn,
    show T (-(-(k-j)+1))=T (-(k-j)) by linarith [t2 (-(-(k-j)+1)),t2 (-(k-j))]]
  ring

private lemma Disk.bstep (h : Disk q) (k : ℤ) : B q (k+4) = q^(k+1)*B q k := by
  unfold B cv
  rw [← (Equiv.addRight (3:ℤ)).tsum_eq,← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [Equiv.coe_addRight,h.vstep,E,E,show k+4-(j+3)=k-j+1 by ring,ss,
    show T (-(k-j+1))=T (-(k-j))+(k-j) by linarith [t2 (-(k-j+1)),t2 (-(k-j))],
    zpow_add₀ h.nz (T (-(k-j))) (k-j),show k+1=j+1+(k-j) by ring,
    zpow_add₀ h.nz (j+1) (k-j)]
  ring

private lemma shift2 (f : ℤ → ℂ) (e : ∀ j, f (j+2)=q^(2*j+1)*f j)
    (nz : q ≠ 0) (e0 : f 0=0) (e1 : f 1=0) (j : ℤ) : f j=0 := by
  have u (i : ℤ) (hi : f i = 0) (k : ℤ) : f (2*k+i) = 0 := by
    refine biInd (p := fun l => f (2*l+i) = 0) (by simpa) ?_ k
    intro l
    rw [show 2*(l+1)+i=2*l+i+2 by ring,e]
    simp [zpow_ne_zero _ nz]
  rcases Int.even_or_odd j with ⟨k,rfl⟩|⟨k,rfl⟩
  · simpa [two_mul] using u 0 e0 k
  exact u 1 e1 k

private lemma Disk.beven (h : Disk q) (i : ℤ) : B q (2*i) = J q^3*E q i := by
  apply sub_eq_zero.mp
  apply shift2 (fun j => B q (2*j)-J q^3*E q j) _ h.nz _ _ i
  · intro j
    have e : E q (j+2) = q^(2*j+1)*E q j := by
      rw [E,E,sa,show s 2=1 by norm_num [s],mul_one,
        show T (-(j+2)) = 2*j+1+T (-j) by linarith [t2 (-(j+2)),t2 (-j)],zpow_add₀ h.nz]
      ring
    rw [show 2*(j+2)=2*j+4 by ring,h.bstep,e]; ring
  · simp [h.bzero,E,s,T]
  · have e := h.bsym 0
    rw [sub_zero,h.bzero] at e
    norm_num [e,E,s,T]

private lemma Disk.bodd (h : Disk q) (i : ℤ) : B q (2*i+1) = 0 := by
  have u (a : ℤ) (ha : B q a=0) (k : ℤ) : B q (4*k+a)=0 := by
    refine biInd (p := fun l => B q (4*l+a)=0) (by simpa) ?_ k
    intro l
    rw [show 4*(l+1)+a=4*l+a+4 by ring,h.bstep]
    simp [zpow_ne_zero _ h.nz]
  have a : B q 1 = 0 := by
    have e := h.bsym 1
    norm_num at e
    linear_combination e/2
  have b : B q 3 = 0 := by
    have e := h.bsym (-1)
    have d := h.bstep (-1)
    norm_num at e d
    linear_combination (e+d)/2
  rcases Int.even_or_odd i with ⟨k,rfl⟩|⟨k,rfl⟩
  · convert u 1 a k using 2; ring
  convert u 3 b k using 2; ring

private lemma Disk.vprod (h : Disk q) (vx : ok (V q) x) (ex : ok (E q) x) (hx : x ≠ 0) :
    ev (V q) x*ev (E q) x = J q^3*ev (E q) (x^2) := by
  obtain ⟨hs,he⟩ := convolution vx ex hx
  rw [he]
  change ev (B q) x = _
  unfold ev
  change ok (B q) x at hs
  rw [doubled hs]
  simp_rw [h.beven,h.bodd,zero_mul,tsum_zero,add_zero]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [zp]; push_cast; ring

private lemma Disk.eok (h : Disk q) (a : Disk x) (b : Disk y) (e : x*y=q) :
    ok (E q) x := by
  unfold ok
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply (summable_geometric_of_lt_one (norm_nonneg x) a.lt).of_norm_bounded
    intro n
    simp only [E,norm_mul,ns,one_mul,norm_zpow,zpow_natCast,norm_pow]
    apply mul_le_of_le_one_left (by positivity)
    apply zpow_le_one₀ h.pos h.lt.le
    have nn : (0:ℤ) ≤ n := by omega
    by_cases hn : n = 0
    · simp [hn,T]
    nlinarith [t2 (-(n:ℤ)),show (1:ℤ) ≤ n by omega]
  apply (summable_geometric_of_lt_one (norm_nonneg y) b.lt).of_norm_bounded
  intro n
  have rel : q^(T n)*x^(-(n:ℤ)) = q^(T (-(n:ℤ)))*y^n := by
    rw [tn,zpow_sub₀ h.nz,zpow_neg,zpow_natCast,zpow_natCast,← e,mul_pow]
    have := a.nz; have := b.nz
    field_simp
  rw [E,neg_neg,mul_assoc,rel,norm_mul,ns,one_mul,norm_mul,norm_zpow,norm_pow]
  apply mul_le_of_le_one_left (by positivity)
  apply zpow_le_one₀ h.pos h.lt.le
  by_cases hn : n = 0
  · simp [hn,T]
  nlinarith [t2 (-(n:ℤ)),show (1:ℤ) ≤ n by omega]

private lemma Disk.dok (h : Disk q) (a : Disk x) (b : Disk y) (e : x*y=q) :
    ok (D q) x := by
  obtain ⟨B,hB,hb⟩ := h.db
  unfold ok
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply ((summable_geometric_of_lt_one (norm_nonneg x) a.lt).mul_left B).of_norm_bounded
    intro n
    rw [norm_mul,zpow_natCast,norm_pow]
    gcongr; apply hb
  rw [← summable_nat_add_iff 2]
  apply ((summable_geometric_of_lt_one (norm_nonneg y) b.lt).mul_left (‖q/x^2‖*B)).of_norm_bounded
  intro n
  have rel : D q (-((n+2:ℕ):ℤ))*x^(-((n+2:ℕ):ℤ)) = -(q/x^2*D q n*y^n) := by
    rw [zpow_neg,zpow_natCast,pow_add,Nat.cast_add,Nat.cast_ofNat,h.dr,← Nat.cast_succ,
      zpow_natCast,pow_succ,← e,mul_pow]
    have := a.nz
    field_simp
  rw [rel,norm_neg,norm_mul,norm_mul,norm_pow]
  gcongr; apply hb

private lemma Disk.kr (h : Disk q) (a : Disk x) (b : Disk y) (e : x*y=q) :
    ev (D q) x*(J q*P x q*P y q)^2 = J q^3*ev (E q) (x^2) := by
  have ex := h.eok a b e
  obtain ⟨vx,hv⟩ := convolution ex (h.dok a b e) a.nz
  rw [← h.eev e ex,← h.vprod vx ex a.nz,V,← hv]
  ring

private lemma Disk.eminus (h : Disk q) : ev (E q) (-1) = 2*P (-q) q*J (q^2) := by
  rw [h.eev (show (-1)*(-q)=q by ring) (unitOk h.es (by simp)),h.first (-1)]
  simp only [neg_one_mul]
  rw [← h.jneg]
  ring

private lemma Disk.k1 (h : Disk q) :
    ev (D (q^4)) q = (J (q^2)/P q (q^2))^2 := by
  have g := h.pow (by decide : 0 < 4)
  have d := h.pow (by decide : 0 < 2)
  have e := g.kr h (h.pow (by decide : 0 < 3)) (by ring)
  rw [g.eev (show q^2*q^2=q^4 by ring) (g.eok d d (by ring))] at e
  have t := d.split q
  rw [show (q^2)^2=q^4 by ring,show q*q^2=q^3 by ring] at t
  have u := d.js
  rw [show (q^2)^2=q^4 by ring] at u
  rw [t,u]
  have := g.jnz
  have := g.pnz h.lt
  have := g.pnz (h.pow (by decide : 0 < 3)).lt
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 g.jnz)
  linear_combination e

private lemma Disk.k2 (h : Disk q) (a : Disk x) (e : x^2=q) :
    ev (D (-q)) x = 2*(J (q^2)/P q (q^2))^2 := by
  have u := h.neg.kr a a.neg (by rw [← e];ring)
  have f : ev (E (-q)) q = ev (E (-q)) (-1) := by
    rw [h.neg.eev (show q*(-1)= -q by ring) ?_,
      h.neg.eev (show (-1)*q= -q by ring) (unitOk h.neg.es (by simp))]
    · ring
    have he (j : ℤ) : E (-q) j*q^j = E (-q) (-j)*(-1:ℂ)^(-j) := by
      rw [E,E,neg_neg,tn,zpow_sub₀ h.neg.nz,sn,
        show (-1:ℂ)^(-j)=s j from sn j,show (-q)^j=s j*q^j by rw [s,← mul_zpow,neg_one_mul]]
      have := zpow_ne_zero j h.nz
      have hs : s j ≠ 0 := zpow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)
      field_simp
      linear_combination -((-q)^(T j))*sqs j
    unfold ok
    simp_rw [he]
    exact (unitOk h.neg.es (x := -1) (by simp)).comp_injective (Equiv.neg ℤ).injective
  rw [e,f,h.neg.eminus,neg_neg,neg_sq,mul_assoc (J (-q)),h.neg.pm2,e,neg_sq] at u
  have z := h.neg.jneg
  rw [neg_neg,neg_sq] at z
  have := (h.pow (by decide : 0 < 2)).pnz h.lt
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 h.neg.jnz)
  linear_combination u + 2*J (-q)^2*J (q^2)*z

private def U (q : ℂ) := cv (E (q^2)) (D q)
private def Z (q : ℂ) (j : ℤ) := s j*q^(j^2)
private def Y (q : ℂ) (j : ℤ) := q^(2*j^2-j)

private lemma Disk.zs (h : Disk q) : Summable (Z q) := by
  unfold Z
  simpa [G] using signs (h.gs 1 0 0 (by decide)) id

private lemma Disk.ys (h : Disk q) : Summable (Y q) := by
  have e := h.gs 2 (-1) 0 (by decide)
  unfold Y
  unfold G at e
  simpa [sub_eq_add_neg] using e

private lemma Disk.zsum (h : Disk q) : ∑' j, Z q j = J q*P q (q^2) := by
  conv_rhs => rw [h.js]
  rw [show P q (q^2)*J (q^2)*P q (q^2) = J (q^2)*P q (q^2)*P q (q^2) by ring]
  apply (h.pow (by decide : 0 < 2)).triple (by ring) _ _ _ h.zs
  · intro j
    rw [Z,Z,ss,zp,neg_mul,neg_mul,mul_left_comm _ (s j),
      ← zpow_add_one₀ h.nz _ |>.trans (mul_comm _ _),← zpow_add₀ h.nz]
    push_cast
    ring_nf
  simp [Z,s]

private lemma Disk.ysum (h : Disk q) : ∑' j, Y q j = J (q^2)/P q (q^2) := by
  have g := h.pow (by decide : 0 < 2)
  have u := (h.pow (by decide : 0 < 4)).triple
    (show (-q)*(-(q^3))=q^4 by ring) (Y q) (by
      intro j
      rw [Y,Y,zp,neg_mul,neg_mul,neg_mul,neg_neg,← zpow_add_one₀ h.nz _ |>.trans (mul_comm _ _),← zpow_add₀ h.nz]
      push_cast; ring_nf) (by simp [Y]) h.ys
  have e := g.split (-q)
  rw [show (q^2)^2=q^4 by ring,show -q*q^2= -(q^3) by ring] at e
  have a := g.js
  rw [show (q^2)^2=q^4 by ring] at a
  rw [u,mul_assoc,← e]
  apply (eq_div_iff (g.pnz h.lt)).mpr
  have v := g.pm2 q
  rw [show (q^2)^2=q^4 by ring] at v
  linear_combination J (q^4)*v-a

private lemma Disk.ue (_h : Disk q) (j : ℤ) :
    E (q^2) j = s j*q^(j^2-j) := by
  rw [E,zp,show ((2:ℕ):ℤ)*T (-j)=j^2-j by push_cast; linarith [t2 (-j)]]

private lemma Disk.uz (h : Disk q) (k : ℤ) :
    cv (Z q) (E (q^2)) k = (∑' j, Y q j)*E q k := by
  unfold cv
  rw [← tsum_mul_right]
  rcases Int.even_or_odd k with ⟨i,hi⟩|⟨i,hi⟩
  · rw [← (Equiv.subLeft i).tsum_eq]
    apply tsum_congr
    intro j
    rw [Equiv.subLeft_apply,Z,h.ue,Y,E,mul_mul_mul_comm,← sa,add_sub_cancel,
      ← zpow_add₀ h.nz,mul_left_comm (q^(_ : ℤ)) (s k),← zpow_add₀ h.nz]
    congr 2
    subst k
    linarith [t2 (-(i+i))]
  rw [← (Equiv.addRight i).tsum_eq]
  apply tsum_congr
  intro j
  rw [Equiv.coe_addRight,Z,h.ue,Y,E,mul_mul_mul_comm,← sa,add_sub_cancel,
    ← zpow_add₀ h.nz,mul_left_comm (q^(_ : ℤ)) (s k),← zpow_add₀ h.nz]
  congr 2
  subst k
  linarith [t2 (-(2*i+1))]

private lemma assocCv {a b c : ℤ → ℂ} (ha : Summable a) (hb : Summable b)
    (hc : ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ‖c j‖ ≤ B) (k : ℤ) :
    cv a (cv b c) k = cv (cv a b) c k := by
  obtain ⟨B,_,bd⟩ := hc
  let f := fun j i => a j*b (i-j)*c (k-i)
  have hs : Summable (Function.uncurry f) := by
    have u := (summable_mul_of_summable_norm ha.norm hb.norm).norm.mul_right B
    apply (u.comp_injective (i := fun p : ℤ × ℤ => (p.1,p.2-p.1))
      (by rintro ⟨i,j⟩ ⟨r,s⟩ h; simp at h ⊢; omega)).of_norm_bounded
    rintro ⟨i,j⟩
    change ‖a i*b (j-i)*c (k-j)‖ ≤ ‖a i*b (j-i)‖*B
    rw [norm_mul]
    gcongr; apply bd
  calc
    _ = ∑' j, ∑' i, f j i := by
      apply tsum_congr
      intro j
      rw [cv,← tsum_mul_left]
      conv_rhs => rw [← (Equiv.addRight j).tsum_eq]
      apply tsum_congr
      intro i
      simp [f,mul_assoc,sub_sub,add_comm]
    _ = _ := by rw [← hs.tsum_comm]; simp only [cv,f,tsum_mul_right]

private lemma Disk.uv (h : Disk q) (k : ℤ) :
    cv (Z q) (U q) k = J (q^2)/P q (q^2)*V q k := by
  rw [U,assocCv h.zs (h.pow (by decide : 0 < 2)).es h.db]
  rw [show cv (Z q) (E (q^2)) = (fun i => (J (q^2)/P q (q^2))*E q i) by
    funext i; rw [← h.ysum]; exact h.uz i]
  simp only [V,cv,mul_assoc,tsum_mul_left]

private lemma tnBound {a : ℤ → ℂ} {b : ℤ → ℝ} (hb : Summable b)
    (h : ∀ i, ‖a i‖ ≤ b i) : ‖∑' j, a j‖ ≤ ∑' j, b j := by
  have u := (hb.of_norm_bounded h).norm
  exact (norm_tsum_le_tsum_norm u).trans (u.tsum_le_tsum h hb)

private lemma Disk.urev (h : Disk q) (k : ℤ) : U q (1-k) = U q k := by
  have g := h.pow (by decide : 0 < 2)
  have en (j : ℤ) : E (q^2) (1-j) = -E (q^2) j := by
    rw [E,E,show 1-j = -j+1 by ring,ss,sn,
      show T (-(-j+1))=T (-j) by linarith [t2 (-(-j+1)),t2 (-j)]]
    ring
  have z := cancel _ 1 en
  have su : Summable fun j => E (q^2) j*D q (k-j) := by
    obtain ⟨B,_,hb⟩ := h.db
    apply (g.es.norm.mul_right B).of_norm_bounded
    intro j
    rw [norm_mul]
    gcongr; apply hb
  unfold U cv
  conv_lhs => rw [← (Equiv.subLeft (1:ℤ)).tsum_eq]
  conv_rhs => rw [← sub_zero (∑' j, E (q^2) j * D q (k-j)),← mul_zero (2:ℂ),← z,
    ← tsum_mul_left,← su.tsum_sub (g.es.mul_left _)]
  apply tsum_congr
  intro j
  rw [Equiv.subLeft_apply,en,show 1-k-(1-j)= -(k-j) by ring,dn]
  ring

private lemma Disk.us (h : Disk q) : Summable (U q) := by
  obtain ⟨B,hB,hb⟩ := h.db
  let v := fun j : ℤ => ‖q‖^(j^2)*B
  have sv : Summable v := by simpa [v] using (h.gauss 1 0 0 (by decide)).mul_right B
  have sn' : Summable fun n : ℕ => U q (-n) := by
    apply ((summable_geometric_of_lt_one (norm_nonneg q) h.lt).mul_right
      (‖q‖⁻¹*(∑' j, v j))).of_norm_bounded
    intro n
    rw [U,cv,← mul_assoc,← tsum_mul_left]
    apply tnBound (sv.mul_left _)
    intro j
    have he : -(n:ℤ)-j = -(((n:ℤ)+j-2)+2) := by ring
    rw [h.ue,he,h.dr,norm_mul,norm_mul,ns,one_mul,norm_zpow,norm_neg,norm_mul,
      norm_zpow,← mul_assoc,← zpow_add₀ h.pos.ne']
    change _ ≤ _*(‖q‖^(j^2)*B)
    rw [← mul_assoc,← zpow_natCast,← zpow_neg_one,← zpow_add₀ h.pos.ne',
      ← zpow_add₀ h.pos.ne',show j^2-j+((n:ℤ)+j-2+1)=(n:ℤ)+ -1+j^2 by ring]
    gcongr; apply hb
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_nat_add_iff 1).mp ?_,sn'⟩
  simpa [show ∀ n : ℕ, U q ((n:ℤ)+1) = U q (-n) by
    intro n; rw [show (n:ℤ)+1=1- -n by ring,h.urev]] using sn'

private lemma Disk.uev (h : Disk q) (hx : ‖x‖ = 1) :
    ev (Z q) x*ev (U q) x = J (q^2)/P q (q^2)*ev (V q) x := by
  have nx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx];norm_num)
  rw [(convolution (unitOk h.zs hx) (unitOk h.us hx) nx).2]
  simp only [ev,h.uv,mul_assoc,tsum_mul_left]

private lemma eeven {a : ℤ → ℂ} (ha : Summable a) (hx : ‖x‖ = 1) :
    ev a x + ev a (-x) = 2*ev (fun j => a (2*j)) (x^2) := by
  have nx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  unfold ev
  have u := unitOk ha hx
  have v := unitOk ha (show ‖-x‖ = 1 by simpa)
  unfold ok at u v
  rw [← u.tsum_add v,doubled (u.add v)]
  have he (i : ℤ) : (-x)^(2*i) = (x^2)^i := by rw [zpow_mul];norm_num
  have ho (i : ℤ) : (-x)^(2*i+1) = -(x^(2*i+1)) := by
    rw [zpow_add₀ (neg_ne_zero.mpr nx),zpow_add₀ nx,he,zp];norm_num
  have he' (i : ℤ) : (-x)^(2*i)=x^(2*i) := by rw [he,zp];norm_num
  simp only [ho,he',mul_neg,add_neg_cancel,tsum_zero,add_zero,← two_mul,tsum_mul_left,zp,
    Nat.cast_ofNat]

private lemma Disk.ue1 (h : Disk q) : ev (fun j => U q (2*j)) 1 = J (q^2)^3 := by
  have eq : (∑' j, U q j) = 2*ev (fun j => U q (2*j)) 1 := by
    rw [doubled h.us]
    have v : ∑' j : ℤ, U q (2*j+1) = ∑' j : ℤ, U q (2*j) := by
      rw [← (Equiv.neg ℤ).tsum_eq]
      simp only [Equiv.neg_apply,show ∀ j : ℤ, 2*(-j)+1=1-2*j by intro j;ring,h.urev]
    rw [v]; simp [ev,two_mul]
  have u := h.uev (x := 1) norm_one
  simp only [ev,one_zpow,mul_one] at u
  rw [h.zsum,h.vsum.tsum_eq,eq] at u
  have g := h.pow (by decide : 0 < 2)
  have := g.pnz h.lt
  have := g.jnz
  rw [h.js] at u
  field_simp at u
  exact u

private def th (q : ℂ) := J q*P q (q^2)
private def tr (q : ℂ) := J (q^2)/P q (q^2)

private lemma Disk.thnz (h : Disk q) : th q ≠ 0 :=
  mul_ne_zero h.jnz ((h.pow (by decide : 0 < 2)).pnz h.lt)
private lemma Disk.trnz (h : Disk q) : tr q ≠ 0 :=
  div_ne_zero (h.pow (by decide : 0 < 2)).jnz ((h.pow (by decide : 0 < 2)).pnz h.lt)

private lemma Disk.thj (h : Disk q) : th q*J (q^2) = J q^2 := by
  rw [th,mul_assoc,← h.js,sq]

private lemma Disk.mix (h : Disk q) : th q*th (-q) = th (q^2)^2 := by
  have u := h.neg.js
  rw [neg_sq] at u
  unfold th
  rw [neg_sq,u,h.js]
  have v := (h.pow (by decide : 0 < 2)).pm2 q
  rw [← v]
  ring

private lemma Disk.prod1 (h : Disk q) :
    th q*th (-q)*tr (q^2) = J (q^2)^3 := by
  rw [h.mix,th,tr]
  have g := h.pow (by decide : 0 < 2)
  have := (g.pow (by decide : 0 < 2)).pnz g.lt
  field_simp
  have a := g.js
  rw [show (q^2)^2=q^4 by ring] at a
  linear_combination -J (q^2)^2*a

private lemma Disk.prod2 (h : Disk q) :
    th q*th (-q)*tr (-(q^2))*P (-(q^2)) (q^2)*th (q^4) = J (q^2)^4 := by
  have g := h.pow (by decide : 0 < 2)
  rw [h.mix,tr,neg_sq,show q^4=(q^2)^2 by ring,g.split (-(q^2)),
    neg_mul,← sq (q^2)]
  have := (g.pow (by decide : 0 < 2)).pnz g.neg.lt
  have gg := g.pow (by decide : 0 < 2)
  have ee : P (-((q^2)^2)) ((q^2)^2)*th ((q^2)^2) = J ((q^2)^2) := by
    rw [th,← mul_assoc,mul_comm _ (J _),gg.jneg,mul_comm,← gg.js]
  have nz := (h.pow (by decide : 0 < 4)).pnz g.neg.lt
  have a := g.thj
  rw [show (q^2)^2=q^4 by ring] at ee a
  field_simp
  linear_combination (th (q^2))^2*J (q^4)*ee + (th (q^2)*J (q^4)+J (q^2)^2)*a

private lemma Disk.zi (h : Disk q) (hx : ‖x‖ = 1) (e : x^2 = -1) :
    ev (Z q) x = th (q^4) := by
  have nx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have odd : (∑' j : ℤ, Z q (2*j+1)*x^(2*j+1)) = 0 := by
    apply cancel _ (-1)
    intro j
    have p (i : ℤ) : x^(2*i+1) = s i*x := by
      rw [zpow_add₀ nx,zpow_one,zpow_mul,show x^(2:ℤ)= -1 by simpa using e];rfl
    rw [p,p,Z,Z,ss,ss,s2,s2,show -1-j= -(j+1) by ring,sn,ss,
      show (2* -(j+1)+1)^2=(2*j+1)^2 by ring]
    ring
  rw [ev,doubled (unitOk h.zs hx),odd,add_zero,th,← (h.pow (by decide : 0 < 4)).zsum]
  apply tsum_congr
  intro i
  rw [Z,Z,s2,one_mul,zpow_mul x,show x^(2:ℤ)= -1 by simpa using e,zp,mul_comm]
  push_cast
  rw [show (2*i)^2=4*i^2 by ring]
  rfl

private lemma Disk.uei (h : Disk q) (hx : ‖x‖ = 1) (e : x^2 = -1) :
    ev (U q) x = (1+x)*(th q*th (-q)*tr (-(q^2))) := by
  have nx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have ep : ev (E q) x = J q*(1-x)*P (-(q^2)) (q^2) := by
    rw [h.eev (show x*(-(x*q))=q by linear_combination -q*e) (unitOk h.es hx),
      h.first x,mul_assoc (J q),mul_assoc, h.pm2,mul_pow,e,neg_one_mul,mul_assoc]
  have u := h.vprod (unitOk h.vsum.summable hx) (unitOk h.es hx) nx
  rw [ep,e,h.eminus] at u
  have v := h.uev hx
  rw [h.zi hx e] at v
  have ht := (h.pow (by decide : 0 < 2)).pnz h.lt
  have hn := (h.pow (by decide : 0 < 4)).thnz
  have hg := h.pow (by decide : 0 < 2)
  have hw := hg.pnz (x := -(q^2)) hg.neg.lt
  have := h.jnz
  apply mul_right_cancel₀ (mul_ne_zero hw hn)
  rw [mul_assoc (1+x),← mul_assoc (th q*th (-q)*_),h.prod2]
  have ve : th (q^4)*ev (U q) x*J q = J (q^2)^2*ev (V q) x := by
    rw [v,h.js]
    field_simp
  apply mul_right_cancel₀ (pow_ne_zero 2 h.jnz)
  linear_combination
    J q*P (-(q^2)) (q^2)*ve + (J (q^2)^2*(1+x)/2)*u +
    (J q*J (q^2)^2*ev (V q) x*P (-(q^2)) (q^2)/2)*e +
    (1+x)*J q^2*J (q^2)^3*h.jneg

private lemma Disk.ue2 (h : Disk q) :
    ev (fun j => U q (2*j)) (-1) = th q*th (-q)*tr (-(q^2)) := by
  have v := eeven h.us Complex.norm_I
  rw [Complex.I_sq,h.uei Complex.norm_I Complex.I_sq,
    h.uei (by simp : ‖-Complex.I‖ = 1) (by rw [neg_sq,Complex.I_sq])] at v
  linear_combination -v/2

-- Four sequences with a common pair of affine reflections.
private def aa (q : ℂ) (k : ℤ) := U q (2*k)
private def bb (q : ℂ) (k : ℤ) := ∑' j : ℤ,
  s j*q^((2*j+2-2*k)^2+(2*j+2-2*k)+2*j+1)*D (-(q^4)) j
private def cc (q : ℂ) (k : ℤ) := ∑' j : ℤ,
  q^((4*j+2-2*k)^2+(4*j+2-2*k)+4*j+1)*D (q^16) j
private def ww (q : ℂ) (k : ℤ) := ∑' j : ℤ,
  s (T (j-k))*q^((k-j)^2-(k-j)+4*j^2+2*j)
private def H (q : ℂ) (k : ℤ) :=
  aa q k/th q + bb q k/th (-(q^4)) + cc q k/(q*tr (q^8)) -
    th (-q)/tr (-(q^2))*ww q k

private lemma Disk.aaform (h : Disk q) (k : ℤ) :
    aa q k = ∑' j : ℤ, s j*q^((j-2*k)^2+(j-2*k))*D q j := by
  rw [aa,U,cv,← (Equiv.subLeft (2*k)).tsum_eq]
  apply tsum_congr
  intro j
  rw [Equiv.subLeft_apply,h.ue,sub_sub_cancel,show 2*k-j=2*k+ -j by ring,sa,s2,sn,one_mul,
    show (2*k+ -j)^2-(2*k+ -j)=(j-2*k)^2+(j-2*k) by ring]

private lemma Disk.a0 (h : Disk q) : aa q 0 = th q*mockPhi10 q := by
  have e := h.phi
  have p : P (-q) q*P q (q^2)=1 := by
    apply mul_left_cancel₀ h.jnz
    rw [← mul_assoc,h.jneg,mul_one,mul_comm,← h.js]
  have u : aa q 0 = ∑' j, F q 1 j := by simp [h.aaform,F]
  rw [u,th]
  linear_combination -P q (q^2)*e - (∑' j, F q 1 j)*p

private lemma Disk.b0 (h : Disk q) : bb q 0 = th (-(q^4))*(-q⁻¹*mockPsi10 (-(q^4))) := by
  let r := -(q^4)
  have g : Disk r := (h.pow (by decide : 0 < 4)).neg
  have p : P (-r) r*P r (r^2)=1 := by
    apply mul_left_cancel₀ g.jnz
    rw [← mul_assoc,g.jneg,mul_one,mul_comm,← g.js]
  have u : q*bb q 0 = -∑' j, r*F r 2 j := by
    rw [bb,← tsum_mul_left,← tsum_neg]
    conv_rhs => rw [← (Equiv.subLeft (-2:ℤ)).tsum_eq]
    apply tsum_congr
    intro j
    have sr : r^(j^2+3*j) = q^(4*(j^2+3*j)) := by
      have he := t2 j
      rw [show r=(-1)*q^4 by simp [r],mul_zpow,zp,
        show (-1:ℂ)^(j^2+3*j)=1 by rw [show j^2+3*j=2*(T j+j) by linarith]; exact s2 _]
      push_cast; rw [one_mul]
    rw [Equiv.subLeft_apply,show -2-j= -(j+2) by ring,F,g.dr,sn,sa,
      show s 2=1 by norm_num [s],mul_one]
    have a : r*(r^((-(j+2))^2+2* -(j+2))*r^(j+1)) = q^(4*(j^2+3*j))*r^2 := by
      rw [← zpow_add₀ g.nz, mul_comm r,← zpow_add_one₀ g.nz,← sr,
        ← zpow_natCast r 2,← zpow_add₀ g.nz]
      push_cast; ring_nf
    have b : q*q^((2*j+2-2*0)^2+(2*j+2-2*0)+2*j+1) = q^(4*(j^2+3*j))*r^2 := by
      rw [mul_comm,← zpow_add_one₀ h.nz,
        show r^2=q^(8:ℤ) by norm_num [r];ring,← zpow_add₀ h.nz]
      ring_nf
    change _*(_*_*D r j) = _
    linear_combination s j*D r j*(b-a)
  have d : th r*mockPsi10 r = ∑' j, r*F r 2 j := by
    rw [th]
    linear_combination P r (r^2)*g.psi + (∑' j,r*F r 2 j)*p
  rw [← d] at u
  change bb q 0 = th r*(-q⁻¹*mockPsi10 r)
  have := h.nz
  field_simp
  linear_combination u

private lemma Disk.c0 (h : Disk q) :
    cc q 0*q = tr (q^8)*mockChi10 (q^8) := by
  have g := h.pow (by decide : 0 < 8)
  have u : cc q 0*q = ∑' j, q^8*G (q^8) 2 3 0 j*D ((q^8)^2) j := by
    rw [cc,← tsum_mul_right]
    apply tsum_congr
    intro j
    rw [G,zp,show (q^8)^2=q^16 by ring,mul_right_comm,← zpow_add_one₀ h.nz,
      ← zpow_natCast q 8,← zpow_add₀ h.nz]
    push_cast;ring_nf
  rw [u,tr,div_mul_eq_mul_div]
  apply (eq_div_iff ((g.pow (by decide : 0 < 2)).pnz g.lt)).mpr
  rw [g.chi,mul_comm]

private lemma Disk.w0 (_h : Disk q) : ww q 0 = ch11H (-(q^2)) := by
  unfold ww ch11H
  apply tsum_congr
  intro j
  let n := j*(5*j+3)/2
  have u : 2*n=5*j^2+3*j := by
    have e : j*(5*j+3)=2*(T j+2*j^2+j) := by linarith [t2 j]
    dsimp [n]; rw [e,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)]
    linarith [t2 j]
  have pn : 0 ≤ n := by
    rcases le_or_gt 0 j with hj|hj
    · nlinarith
    nlinarith [show j ≤ -1 by omega]
  change _ = s j*(-(q^2))^n.toNat
  rw [← zpow_natCast,Int.toNat_of_nonneg pn,show -(q^2)=(-1)*q^2 by ring,mul_zpow,
    show (-1:ℂ)^n=s n from rfl,zp,← mul_assoc,← sa,
    show j+n=T j+2*(j^2+j) by linarith [t2 j],sa,s2,mul_one,sub_zero]
  push_cast
  rw [u];ring_nf

private lemma Disk.plus (h : Disk q) : ∑' j : ℤ, q^(j^2) = th (-q) := by
  rw [th,← h.neg.zsum]
  apply tsum_congr
  intro j
  rw [Z,show -q=(-1)*q by ring,mul_zpow,← mul_assoc,
    show s j*(-1:ℂ)^(j^2)=1 by
      change s j*s (j^2)=1
      rw [← sa,show j+j^2=2*T j by linarith [t2 j],s2],one_mul]

private lemma Disk.thetaPhi (h : Disk q) :
    RamanujanLostNotebook.PartV.thetaPhi q = th (-q) := by
  rw [RamanujanLostNotebook.PartV.thetaPhi,← h.plus]
  apply tsum_congr
  intro j
  rw [← zpow_natCast,Nat.cast_pow,Int.natCast_natAbs,sq_abs]

private lemma Disk.tpsi (h : Disk q) :
    RamanujanLostNotebook.PartV.thetaPsi q = tr q := by
  rw [tr,← h.ysum,RamanujanLostNotebook.PartV.thetaPsi,
    ← tsum_even_add_odd (f := fun n : ℕ => q^(n*(n+1)/2))
      (h.tris.comp_injective (i := fun i => 2*i) (by intro i j; simp))
      (h.tris.comp_injective (i := fun i => 2*i+1) (by intro i j; simp))]
  have a := h.ys.comp_injective (i := fun i : ℕ => -(i:ℤ)) (by intro i j; simp)
  have b := h.ys.comp_injective (i := fun i : ℕ => ((i:ℤ)+1)) (by intro i j; simp)
  have t : (∑' i : ℕ, Y q (-(i:ℤ)))+(∑' i : ℕ, Y q ((i:ℤ)+1)) = ∑' j, Y q j := by
    have e := tsum_of_nat_of_neg_add_one (f := fun j => Y q (-j)) a
      (by simpa [Function.comp_def] using b)
    rw [← (Equiv.neg ℤ).tsum_eq (Y q)]
    simpa using e.symm
  rw [← t]
  congr 1
  · apply tsum_congr
    intro i
    rw [Y,← zpow_natCast,← tc]
    congr 1
    push_cast
    linarith [t2 (2*(i:ℤ))]
  apply tsum_congr
  intro i
  rw [Y,← zpow_natCast,← tc]
  congr 1
  push_cast
  linarith [t2 (2*(i:ℤ)+1)]

private lemma Disk.evenOdd (h : Disk q) :
    th (-q) = th (-(q^4))+2*q*tr (q^8) := by
  have su := h.gs 1 0 0 (by decide)
  unfold G at su
  simp only [one_mul,zero_mul,add_zero] at su
  rw [← h.plus,doubled su,← (h.pow (by decide : 0 < 4)).plus]
  congr 1
  · apply tsum_congr; intro j; rw [zp];push_cast;ring_nf
  have so := su.comp_injective (i := fun j : ℤ => 2*j+1) (by intro i j e;dsimp at e;omega)
  change Summable (fun j : ℤ => q^((2*j+1)^2)) at so
  rw [doubled so,tr,← (h.pow (by decide : 0 < 8)).ysum]
  have a : ∑' j : ℤ, q^((2*(2*j)+1)^2) = q*∑' j, Y (q^8) j := by
    rw [← (Equiv.neg ℤ).tsum_eq,← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [Equiv.neg_apply,Y,zp,mul_comm q,← zpow_add_one₀ h.nz];push_cast;ring_nf
  have b : ∑' j : ℤ, q^((2*(2*j+1)+1)^2) = q*∑' j, Y (q^8) j := by
    rw [← (Equiv.addRight (-1:ℤ)).tsum_eq,← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [Equiv.coe_addRight,Y,zp,mul_comm q,← zpow_add_one₀ h.nz];push_cast;ring_nf
  rw [a,b];ring

private lemma Disk.kprod (h : Disk q) : tr q^2 = th (-q)*tr (q^2) := by
  have a := h.mix
  have b := h.prod1
  have t : th q*tr q = J q*J (q^2) := by
    rw [th,tr]
    have := (h.pow (by decide : 0 < 2)).pnz h.lt
    field_simp
  apply mul_left_cancel₀ h.thnz
  rw [← mul_assoc, b,sq,← mul_assoc,t,tr]
  have := (h.pow (by decide : 0 < 2)).pnz h.lt
  rw [h.js]
  field_simp

private lemma seriesProduct (a b f : ℤ → ℂ) (d r : ℤ)
    (form : ∀ k, f k = ∑' j, a j*b (k-r-d*j))
    (ha : Summable a) (hb : Summable b) (hx : ‖x‖ = 1) :
    ok f x ∧ ev f x = x^r*ev a (x^d)*ev b x := by
  have nx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx];norm_num)
  have ha' := unitOk ha (show ‖x^d‖ = 1 by rw [norm_zpow,hx,one_zpow])
  have hb' := unitOk hb hx
  unfold ok at ha' hb'
  let e : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p => (p.2,p.1-r-d*p.2),
    fun p => (p.2+r+d*p.1,p.1),by rintro ⟨i,j⟩;dsimp;congr 1;ring,
    by rintro ⟨i,j⟩;dsimp;congr 1;ring⟩
  let u := fun p : ℤ × ℤ => a p.1*(x^d)^p.1*(b p.2*x^p.2)
  have hs : Summable u := summable_mul_of_summable_norm
    (f := fun j => a j*(x^d)^j) (g := fun j => b j*x^j) ha'.norm hb'.norm
  have ht := (hs.mul_left (x^r)).comp_injective e.injective
  have key (k : ℤ) : f k*x^k = ∑' j, x^r*u (e (k,j)) := by
    rw [form,← tsum_mul_right]
    apply tsum_congr
    intro j
    dsimp [u,e]
    rw [← zpow_mul,zpow_sub₀ nx,zpow_sub₀ nx]
    have := zpow_ne_zero r nx
    have := zpow_ne_zero (d*j) nx
    field_simp
  unfold ok ev
  simp_rw [key]
  refine ⟨ht.prod,?_⟩
  rw [mul_assoc,Summable.tsum_mul_tsum ha' hb' hs,← tsum_mul_left]
  exact (ht.tsum_prod.symm.trans (e.tsum_eq (fun p => x^r*u p)))

private lemma Disk.ye (h : Disk q) (hx : x=1 ∨ x= -1) : ev (Y q) x = tr (x*q) := by
  rcases hx with rfl|rfl
  · simpa [ev,tr] using h.ysum
  rw [neg_one_mul,tr,← h.neg.ysum,ev]
  apply tsum_congr
  intro j
  rw [Y,Y,show -q=(-1)*q by ring,mul_zpow,mul_comm]
  change s j*_ = s (2*j^2-j)*_
  rw [sub_eq_add_neg,sa,s2,sn,one_mul]

private def Qw (q : ℂ) (j : ℤ) := (-(q^2))^T (-j)

private lemma Disk.qws (h : Disk q) : Summable (Qw q) := by
  apply Summable.of_norm
  have e := (h.pow (by decide : 0 < 2)).neg.es.norm
  simpa only [E,norm_mul,ns,one_mul,Qw] using e

private lemma Disk.qwe (h : Disk q) (hx : x=1 ∨ x= -1) :
    ev (Qw q) x = (1+x)*tr (-(q^2)) := by
  let r := -(q^2)
  have g : Disk r := (h.pow (by decide : 0 < 2)).neg
  rcases hx with rfl|rfl
  · rw [ev,← g.tpsi]
    simp only [one_zpow,mul_one]
    rw [← (Equiv.neg ℤ).tsum_eq (Qw q)]
    have su : Summable (fun i : ℤ => Qw q (-i)) :=
      h.qws.comp_injective (Equiv.neg ℤ).injective
    have a := su.comp_injective (i := fun i : ℕ => (i:ℤ)) Nat.cast_injective
    have b := su.comp_injective (i := fun i : ℕ => -((i:ℤ)+1)) (by intro i j; simp)
    change (∑' j : ℤ, Qw q (-j)) = _
    rw [tsum_of_nat_of_neg_add_one (f := fun j => Qw q (-j)) a b]
    simp only [Qw,neg_neg,show ∀ n : ℕ, T (-((n:ℤ)+1))=T n by
      intro n; linarith [t2 (-((n:ℤ)+1)),t2 n],tc,zpow_natCast,thetaPsi,r,add_mul,one_mul]
  rw [ev,show 1+(-1:ℂ)=0 by ring,zero_mul]
  apply cancel _ 1
  intro j
  change Qw q (1-j)*s (1-j) = -(Qw q j*s j)
  rw [Qw,Qw,show 1-j= -j+1 by ring,ss,sn,
    show T (-(-j+1))=T (-j) by linarith [t2 (-(-j+1)),t2 (-j)],mul_neg]

private lemma Disk.wev (h : Disk q) (hx : x=1 ∨ x= -1) :
    ok (ww q) x ∧ ev (ww q) x = tr (x*q^2)*((1+x)*tr (-(q^2))) := by
  have g := h.pow (by decide : 0 < 2)
  have v := seriesProduct (fun j => Y (q^2) (-j)) (Qw q) (ww q) 1 0 (by
    intro k
    unfold ww
    apply tsum_congr
    intro j
    rw [sub_zero,one_mul,Y,Qw,show -(q^2)=(-1)*q^2 by ring,mul_zpow,
      show -(k-j)=j-k by ring,show (-1:ℂ)^T (j-k)=s (T (j-k)) from rfl,
      mul_left_comm,zp,zp,← zpow_add₀ h.nz]
    push_cast
    rw [t2]
    ring_nf) (g.ys.comp_injective (Equiv.neg ℤ).injective) h.qws
    (show ‖x‖=1 by rcases hx with rfl|rfl <;> simp)
  have a : ev (fun j => Y (q^2) (-j)) x = ev (Y (q^2)) x := by
    unfold ev
    rw [← (Equiv.neg ℤ).tsum_eq]
    rcases hx with rfl|rfl <;> simp [zpow_neg,← inv_zpow]
  rw [zpow_one,zpow_zero,one_mul,a,g.ye hx,h.qwe hx] at v
  exact v

private lemma Disk.bev (h : Disk q) (hx : x=1 ∨ x= -1) :
    ok (bb q) x ∧ ev (bb q) x = x*(q*(2*tr (q^4)^2))*tr (x*q^2) := by
  have g := h.pow (by decide : 0 < 4)
  have d := h.pow (by decide : 0 < 2)
  let a := fun j : ℤ => q*(D (-(q^4)) j*(-(q^2))^j)
  have ha : Summable a := (g.neg.dok d.neg d (by ring)).mul_left q
  have v := seriesProduct a (Y (q^2)) (bb q) 1 1 (by
    intro k
    unfold bb
    apply tsum_congr
    intro j
    dsimp only [a]
    rw [Y,one_mul,show -(q^2)=(-1)*q^2 by ring,mul_zpow,
      show (-1:ℂ)^j=s j from rfl,zp,zp,show (2*j+2-2*k)^2+(2*j+2-2*k)+2*j+1 =
        (2:ℕ)*j+(2:ℕ)*(2*(k-1-j)^2-(k-1-j))+1 by push_cast;ring,
      zpow_add_one₀ h.nz,zpow_add₀ h.nz];ring) ha d.ys
    (show ‖x‖=1 by rcases hx with rfl|rfl <;> simp)
  have ae : ev a x = q*ev (D (-(q^4))) (-(q^2)*x) := by
    rw [ev,ev,← tsum_mul_left]
    apply tsum_congr
    intro i; rw [mul_zpow]; unfold a;ring
  have y : Disk (-(q^2)*x) := by
    rcases hx with rfl|rfl
    · simpa using d.neg
    simpa using d
  have e : (-(q^2)*x)^2=q^4 := by rcases hx with rfl|rfl <;> ring
  rw [zpow_one,ae,g.k2 y e,d.ye hx] at v
  exact v

private lemma Disk.cev (h : Disk q) (hx : x=1 ∨ x= -1) :
    ok (cc q) x ∧ ev (cc q) x = x*(q*tr (q^4)^2)*tr (x*q^2) := by
  have g := h.pow (by decide : 0 < 4)
  have d := h.pow (by decide : 0 < 2)
  let a := fun j : ℤ => q*(D (q^16) j*(q^4)^j)
  have ha : Summable a :=
    ((h.pow (by decide : 0 < 16)).dok g (h.pow (by decide : 0 < 12)) (by ring)).mul_left q
  have v := seriesProduct a (Y (q^2)) (cc q) 2 1 (by
    intro k
    unfold cc
    apply tsum_congr
    intro j
    dsimp only [a]
    rw [Y,zp,zp,show (4*j+2-2*k)^2+(4*j+2-2*k)+4*j+1 =
        (4:ℕ)*j+(2:ℕ)*(2*(k-1-2*j)^2-(k-1-2*j))+1 by push_cast;ring,
      zpow_add_one₀ h.nz,zpow_add₀ h.nz];ring) ha d.ys
    (show ‖x‖=1 by rcases hx with rfl|rfl <;> simp)
  have ae : ev a 1 = q*tr (q^4)^2 := by
    have u := g.k1
    rw [show (q^4)^4=q^16 by ring] at u
    rw [tr,← u]; simp [ev,a,tsum_mul_left]
  rw [zpow_one,show x^(2:ℤ)=1 by rcases hx with rfl|rfl <;> norm_num,ae,d.ye hx] at v
  exact v

private lemma Disk.samples (h : Disk q) (hx : x=1 ∨ x= -1) :
    HasSum (fun k => H q k*x^k) 0 := by
  have ha : HasSum (fun k => aa q k*x^k) (th q*th (-q)*tr (x*q^2)) := by
    have u : ok (aa q) x := unitOk
      (h.us.comp_injective (i := fun j : ℤ => 2*j) (by intro i j e;dsimp at e;omega))
      (by rcases hx with rfl|rfl <;> simp)
    unfold ok at u
    rw [u.hasSum_iff]
    change ev (fun j => U q (2*j)) x = _
    rcases hx with rfl|rfl
    · rw [one_mul,h.ue1,h.prod1]
    rw [neg_one_mul,h.ue2]
  obtain ⟨sb,eb⟩ := h.bev hx
  obtain ⟨sc,ec⟩ := h.cev hx
  obtain ⟨sw,ew⟩ := h.wev hx
  unfold ok at sb sc sw
  unfold ev at eb ec ew
  have v := (((ha.div_const (th q)).add ((sb.hasSum_iff.mpr eb).div_const
    (th (-(q^4))))).add ((sc.hasSum_iff.mpr ec).div_const (q*tr (q^8)))).sub
    ((sw.hasSum_iff.mpr ew).mul_left (th (-q)/tr (-(q^2))))
  convert v using 1 <;> try rfl
  · funext k
    simp only [H,div_eq_mul_inv]
    ring
  have kp := (h.pow (by decide : 0 < 4)).kprod
  rw [show (q^4)^2=q^8 by ring] at kp
  have := h.thnz
  have := (h.pow (by decide : 0 < 4)).neg.thnz
  have := (h.pow (by decide : 0 < 8)).trnz
  have := (h.pow (by decide : 0 < 2)).neg.trnz
  have := h.nz
  rw [kp,h.evenOdd]
  rcases hx with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> field_simp <;> ring

private def aE (k j : ℤ) := (j-2*k)^2+(j-2*k)
private def bE (k j : ℤ) := (2*j+2-2*k)^2+(2*j+2-2*k)+2*j+1
private def cE (k j : ℤ) := (4*j+2-2*k)^2+(4*j+2-2*k)+4*j+1

private lemma Disk.ags (h : Disk q) (k : ℤ) : Summable fun j => s j*q^(aE k j) := by
  apply signs _ id
  convert h.gs 1 (1-4*k) (4*k^2-2*k) (by decide) using 1
  funext j; rw [G,aE];ring_nf
private lemma Disk.bgs (h : Disk q) (k : ℤ) : Summable fun j => s j*q^(bE k j) := by
  apply signs _ id
  convert h.gs 4 (12-8*k) (4*k^2-10*k+7) (by decide) using 1
  funext j; rw [G,bE];ring_nf
private lemma Disk.cgs (h : Disk q) (k : ℤ) : Summable fun j => q^(cE k j) := by
  convert h.gs 16 (24-16*k) (4*k^2-10*k+7) (by decide) using 1
  funext j; rw [G,cE];ring_nf

private lemma reflSum {f g : ℤ → ℂ} {z : ℂ} (d : ℤ) (r : ℂ)
    (hf : Summable f) (hg : HasSum g z) (a : ℤ → ℂ)
    (p : ∀ j, a (d-j)=r*(g j-f j)) :
    ∑' j, a j = r*(z-∑' j, f j) := by
  rw [← (Equiv.subLeft d).tsum_eq,← ((hg.sub hf.hasSum).mul_left r).tsum_eq]
  exact tsum_congr p

private lemma Disk.ra (h : Disk q) (k : ℤ) :
    aa q (-2-k) = q^(4*k+4)*(-2*q^(-2*k-1)*th q-aa q k) := by
  simp_rw [h.aaform]
  have v : HasSum (fun j : ℤ => -2*q^(-2*k-1)*Z q (j-2*k))
      (-2*q^(-2*k-1)*th q) := by
    rw [th,← h.zsum]
    exact (((Equiv.subRight (2*k)).hasSum_iff).mpr h.zs.hasSum).mul_left _
  refine reflSum (-4) _ (h.ds (h.ags k)) v _ ?_
  intro j
  change s (-4-j)*q^(aE (-2-k) (-4-j))*D q (-4-j) = _
  have eq : D q (-4-j)= -(q^(j+2+1)*(2+q^(j+1)*D q j)) := by
    rw [show -4-j= -(j+2+2) by ring,h.dr,h.dd]
  rw [eq,Z,show s (-4-j)=s j by rw [show -4-j= -(2*2+j) by ring,sn,sa,s2,one_mul],
    show s (j-2*k)=s j by rw [sub_eq_add_neg,sa,sn,s2,mul_one]]
  have e : q^(aE (-2-k) (-4-j))*q^(j+2+1) =
      q^(4*k+4)*q^(-2*k-1)*q^((j-2*k)^2) := by
    simp only [← zpow_add₀ h.nz,aE];ring_nf
  have f : q^(aE (-2-k) (-4-j))*q^(j+2+1)*q^(j+1) = q^(4*k+4)*q^(aE k j) := by
    simp only [← zpow_add₀ h.nz,aE];ring_nf
  linear_combination -2*s j*e - s j*D q j*f

private lemma Disk.rb (h : Disk q) (k : ℤ) :
    bb q (-2-k) = q^(4*k+4)*(2*q^(-2*k-1)*th (-(q^4))-bb q k) := by
  let r := -(q^4)
  have g : Disk r := (h.pow (by decide : 0 < 4)).neg
  have v : HasSum (fun j : ℤ => 2*q^(-2*k-1)*(q^4)^((j+(1-k))^2))
      (2*q^(-2*k-1)*th (-(q^4))) := by
    have u := (h.pow (by decide : 0 < 4)).gs 1 0 0 (by decide)
    unfold G at u
    simp only [one_mul,zero_mul,add_zero] at u
    rw [← (h.pow (by decide : 0 < 4)).plus]
    exact (((Equiv.addRight (1-k)).hasSum_iff).mpr u.hasSum).mul_left _
  refine reflSum (-4) _ (g.ds (h.bgs k)) v _ ?_
  intro j
  change s (-4-j)*q^(bE (-2-k) (-4-j))*D r (-4-j) = _
  have eq : D r (-4-j) = s j*q^(4*(j+3))*(2-s j*q^(4*(j+1))*D r j) := by
    rw [show -4-j= -(j+2+2) by ring,g.dr,g.dd]
    have er (i : ℤ) : r^i = s i*q^(4*i) := by
      rw [show r=(-1)*q^4 by simp [r],mul_zpow,zp]; push_cast;rfl
    rw [er,er,ss,sa,show s 2=1 by norm_num [s],ss]
    ring_nf
  rw [eq,show s (-4-j)=s j by rw [show -4-j= -(2*2+j) by ring,sn,sa,s2,one_mul],zp]
  push_cast
  have e : q^(bE (-2-k) (-4-j))*q^(4*(j+3)) =
      q^(4*k+4)*q^(-2*k-1)*q^(4*(j+(1-k))^2) := by
    simp only [← zpow_add₀ h.nz,bE];ring_nf
  have f : q^(bE (-2-k) (-4-j))*q^(4*(j+3))*q^(4*(j+1)) =
      q^(4*k+4)*q^(bE k j) := by
    simp only [← zpow_add₀ h.nz,bE];ring_nf
  linear_combination 2*e - s j*D r j*f +
    q^(bE (-2-k) (-4-j))*q^(4*(j+3))*(2-s j*q^(4*(j+1))*D r j)*sqs j

private lemma Disk.rc (h : Disk q) (k : ℤ) :
    cc q (-2-k) = -(q^(4*k+4)*cc q k) := by
  unfold cc
  rw [← (Equiv.subLeft (-2:ℤ)).tsum_eq,← tsum_mul_left,← tsum_neg]
  apply tsum_congr
  intro j
  rw [Equiv.subLeft_apply,show -2-j= -(j+2) by ring,(h.pow (by decide : 0 < 16)).dr,
    zp,mul_neg,← mul_assoc,← zpow_add₀ h.nz,← mul_assoc,← zpow_add₀ h.nz]
  push_cast
  ring_nf

private lemma Disk.rw1 (h : Disk q) (k : ℤ) :
    ww q (-2-k) = -(q^(4*k+4)*ww q k) := by
  unfold ww
  rw [← (Equiv.subLeft (-1:ℤ)).tsum_eq,← tsum_mul_left,← tsum_neg]
  apply tsum_congr
  intro j
  have t : T (-1-j-(-2-k))=T (j-k)+2*(k-j)+1 := by
    linarith [t2 (-1-j-(-2-k)),t2 (j-k)]
  rw [Equiv.subLeft_apply,t,ss,sa,s2,mul_one,neg_mul,mul_left_comm _ (s _),← zpow_add₀ h.nz]
  ring_nf

private lemma Disk.rw2 (h : Disk q) (k : ℤ) :
    ww q (3-k) = -(q^(6-4*k)*ww q k) := by
  unfold ww
  rw [← (Equiv.neg ℤ).tsum_eq,← tsum_mul_left,← tsum_neg]
  apply tsum_congr
  intro j
  have t : T (-j-(3-k))=T (j-k)+2*(j-k+1)+1 := by
    linarith [t2 (-j-(3-k)),t2 (j-k)]
  rw [Equiv.neg_apply,t,ss,sa,s2,mul_one,neg_mul,mul_left_comm _ (s _),← zpow_add₀ h.nz]
  ring_nf

private lemma Disk.az (h : Disk q) (k : ℤ) : HasSum (fun j => s j*q^(aE k j)) 0 := by
  apply (h.ags k).hasSum_iff.mpr
  apply cancel _ (4*k-1)
  intro j
  rw [show 4*k-1-j=2*(2*k)+ -(j+1) by ring,sa,s2,sn,ss,one_mul,neg_mul]
  unfold aE;ring_nf

private lemma Disk.sa' (h : Disk q) (k : ℤ) :
    aa q (3-k) = q^(6-4*k)*(-2*q^(2*k-2)*th q-aa q k) := by
  simp_rw [h.aaform]
  have v : HasSum (fun j : ℤ => -2*q^(2*k-2)*Z q (j-(2*k-1)))
      (-2*q^(2*k-2)*th q) := by
    rw [th,← h.zsum]
    exact (((Equiv.subRight (2*k-1)).hasSum_iff).mpr h.zs.hasSum).mul_left _
  have v' : HasSum (fun j => 2*(s j*q^(aE k j)) + -2*q^(2*k-2)*Z q (j-(2*k-1)) +
      2*q^(4*k-6)*(s j*q^(aE k (j+1)))) (-2*q^(2*k-2)*th q) := by
    have w : HasSum (fun j => s j*q^(aE k (j+1))) 0 := by
      simpa only [Function.comp_apply,Equiv.coe_addRight,ss,neg_mul,neg_neg,neg_zero] using
        (((Equiv.addRight (1:ℤ)).hasSum_iff.mpr (h.az k)).neg)
    simpa only [mul_zero,zero_add,add_zero] using
      ((((h.az k).mul_left 2).add v).add (w.mul_left (2*q^(4*k-6))))
  refine reflSum 4 _ (h.ds (h.ags k)) v' _ ?_
  intro j
  change s (4-j)*q^(aE (3-k) (4-j))*D q (4-j) = _
  have eq : D q (4-j)=2+q^(3-j)*(2+q^(1-j)*(2-D q j)) := by
    rw [show 4-j= -j+2+2 by ring,h.dd,h.dd,dn];ring_nf
  rw [eq,Z,show s (4-j)=s j by rw [show 4-j=2*2+ -j by ring,sa,s2,sn,one_mul],
    show s (j-(2*k-1))= -s j by rw [show j-(2*k-1)=j+ -(2*k)+1 by ring,ss,sa,sn,s2,mul_one]]
  have e1 : q^(aE (3-k) (4-j))=q^(6-4*k)*q^(4*k-6)*q^(aE k (j+1)) := by
    simp only [aE,← zpow_add₀ h.nz];ring_nf
  have e2 : q^(aE (3-k) (4-j))*q^(3-j)=q^(6-4*k)*q^(2*k-2)*q^((j-(2*k-1))^2) := by
    simp only [aE,← zpow_add₀ h.nz];ring_nf
  have e3 : q^(aE (3-k) (4-j))*q^(3-j)*q^(1-j)=q^(6-4*k)*q^(aE k j) := by
    simp only [aE,← zpow_add₀ h.nz];ring_nf
  linear_combination 2*s j*e1 + 2*s j*e2 + (2-D q j)*s j*e3

private lemma Disk.sb' (h : Disk q) (k : ℤ) :
    bb q (3-k) = -(q^(6-4*k)*bb q k) := by
  have u : HasSum (fun j => s j*q^(bE k j)) 0 := by
    apply (h.bgs k).hasSum_iff.mpr
    apply cancel _ (2*k-3)
    intro j
    rw [show 2*k-3-j=2*(k-2)+ -j+1 by ring,ss,sa,s2,sn,one_mul,neg_mul]
    unfold bE;ring_nf
  have v := u.mul_left (2:ℂ)
  rw [mul_zero] at v
  rw [← mul_neg,← zero_sub]
  refine reflSum 0 _ ((h.pow (by decide : 0 < 4)).neg.ds (h.bgs k)) v _ ?_
  intro j
  change s (0-j)*q^(bE (3-k) (0-j))*D (-(q^4)) (0-j) = _
  rw [zero_sub,sn,dn,show bE (3-k) (-j)=6-4*k+bE k j by unfold bE;ring,zpow_add₀ h.nz]
  ring

private lemma Disk.sc' (h : Disk q) (k : ℤ) :
    cc q (3-k) = q^(6-4*k)*(2*(q^(2*k-1)*tr (q^8))-cc q k) := by
  have u : HasSum (fun j => q^(cE k j)) (q^(2*k-1)*tr (q^8)) := by
    apply (h.cgs k).hasSum_iff.mpr
    rw [tr,← (h.pow (by decide : 0 < 8)).ysum,← tsum_mul_left]
    rcases Int.even_or_odd k with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [← (Equiv.addRight (i-1)).tsum_eq]
      apply tsum_congr
      intro j
      rw [Equiv.coe_addRight,cE,Y,zp,← zpow_add₀ h.nz];push_cast;ring_nf
    rw [← (Equiv.subLeft i).tsum_eq]
    apply tsum_congr
    intro j
    rw [Equiv.subLeft_apply,cE,Y,zp,← zpow_add₀ h.nz];push_cast;ring_nf
  refine reflSum 0 _ ((h.pow (by decide : 0 < 16)).ds (h.cgs k)) (u.mul_left 2) _ ?_
  intro j
  change q^(cE (3-k) (0-j))*D (q^16) (0-j) = _
  rw [zero_sub,dn,show cE (3-k) (-j)=6-4*k+cE k j by unfold cE;ring,zpow_add₀ h.nz]
  ring

private lemma Disk.ref1 (h : Disk q) (k : ℤ) :
    H q (-2-k) = -(q^(4*k+4)*H q k) := by
  rw [H,H,h.ra,h.rb,h.rc,h.rw1]
  have := h.thnz
  have := (h.pow (by decide : 0 < 4)).neg.thnz
  simp only [mul_sub,sub_div,mul_div_assoc,mul_div_cancel_right₀ _ h.thnz,
    mul_div_cancel_right₀ _ (h.pow (by decide : 0 < 4)).neg.thnz]
  ring

private lemma Disk.ref2 (h : Disk q) (k : ℤ) :
    H q (3-k) = -(q^(6-4*k)*H q k) := by
  rw [H,H,h.sa',h.sb',h.sc',h.rw2,show 2*k-1=2*k-2+1 by ring,zpow_add_one₀ h.nz]
  have := h.thnz
  have := (h.pow (by decide : 0 < 8)).trnz
  have := h.nz
  field_simp
  ring

-- On a small disk the two samples and reflections determine all the coefficients.
private lemma Disk.unique (h : Disk q) (small : ‖q‖ < 1/4) : H q 0 = 0 := by
  have sum : HasSum (H q) 0 := by simpa using h.samples (x := 1) (.inl rfl)
  have alt := h.samples (x := -1) (.inr rfl)
  let m := ∑' j, ‖H q j‖
  have n := sum.summable.norm
  have half : ‖H q 0‖ + ‖H q 1‖ ≤ 2*m/3 := by
    let cut := fun j : ℤ => if j=0 ∨ j=1 then 0 else H q j
    have a : HasSum cut (-(H q 0+H q 1)) := by
      convert (sum.sub ((hasSum_ite_eq (0:ℤ) (H q 0)).add (hasSum_ite_eq (1:ℤ) (H q 1)))) using 1 <;> try rfl
      · funext j
        by_cases hj : j=0 <;> by_cases hk : j=1 <;> simp [cut,hj,hk,eq_comm]
      simp
    have b := (n.hasSum.sub ((hasSum_ite_eq (0:ℤ) ‖H q 0‖).add (hasSum_ite_eq (1:ℤ) ‖H q 1‖)))
    have est (i : ℤ) (hi : i = 0 ∨ i = 1) : ‖H q i‖ ≤ m - (‖H q 0‖+‖H q 1‖) := by
      let w := fun j => (cut j+s i*(cut j*s j))/2
      have c : HasSum (fun j => cut j*s j) (-(H q 0-H q 1)) := by
        convert (alt.sub ((hasSum_ite_eq (0:ℤ) (H q 0)).sub (hasSum_ite_eq (1:ℤ) (H q 1)))) using 1 <;> try rfl
        · funext j
          by_cases hj : j=0 <;> by_cases hk : j=1 <;> simp [cut,hj,hk,s,eq_comm]
        simp
      have hw : HasSum w (-H q i) := by
        convert (a.add (c.mul_left (s i))).div_const 2 using 1 <;> try rfl
        rcases hi with rfl|rfl <;> norm_num [s] <;> ring
      rw [← norm_neg,← hw.tsum_eq,show m-(‖H q 0‖+‖H q 1‖) = _ from b.tsum_eq.symm]
      apply tnBound b.summable
      intro j
      have e : ‖w j‖ ≤ ‖cut j‖ := by
        unfold w
        rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
        apply (norm_add_le ..).trans
        rw [norm_mul,norm_mul,ns,ns]; linarith
      apply e.trans
      by_cases hj : j=0 <;> by_cases hk : j=1 <;> simp [cut,hj,hk,eq_comm]
    linarith [est 0 (.inl rfl),est 1 (.inr rfl)]
  have hn : H q (-1) = 0 := by
    have u := h.ref1 (-1)
    norm_num at u
    linear_combination u/2
  have g (a : ℤ) (ha : 2 ≤ a) : ‖q^a‖ ≤ 1/16 := by
    rw [norm_zpow]
    apply (zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le ha).trans
    norm_num
    nlinarith [h.pos]
  have c := ((hasSum_ite_eq 0 ‖H q 0‖).add (hasSum_ite_eq 1 ‖H q 1‖)).add
    ((((Equiv.subLeft (-2:ℤ)).hasSum_iff.mpr n.hasSum).add
      ((Equiv.subLeft (3:ℤ)).hasSum_iff.mpr n.hasSum)).mul_left (1/16))
  have d : m ≤ ‖H q 0‖+‖H q 1‖+1/16*(m+m) := by
    apply hasSum_le _ n.hasSum c
    intro j
    simp only [Function.comp_apply,Equiv.subLeft_apply]
    by_cases a : j=0
    · subst j; simp; positivity
    by_cases b : j=1
    · subst j; simp; positivity
    rw [if_neg a,if_neg b,add_zero,zero_add,mul_add]
    rcases lt_or_ge j (-1) with hj|hj
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have v := h.ref1 (-2-j)
      rw [show -2-(-2-j)=j by ring] at v
      conv_lhs => rw [v,norm_neg,norm_mul]
      exact mul_le_mul_of_nonneg_right (g _ (by omega)) (norm_nonneg _)
    by_cases u : j= -1
    · subst j;rw [hn,norm_zero];positivity
    apply le_add_of_nonneg_of_le (by positivity)
    have v := h.ref2 (3-j)
    rw [show 3-(3-j)=j by ring] at v
    conv_lhs => rw [v,norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_right (g _ (by omega)) (norm_nonneg _)
  exact norm_le_zero_iff.mp (by linarith [norm_nonneg (H q 1)])

private lemma Disk.small (h : Disk q) (hs : ‖q‖ < 1/4) :
    (q^2*mockPhi10 q-q*mockPsi10 (-(q^4))+mockChi10 (q^8))*thetaPsi (-(q^2)) =
      q^2*RamanujanLostNotebook.PartV.thetaPhi q*ch11H (-(q^2)) := by
  have u := h.unique hs
  have g := h.pow (by decide : 0 < 8)
  have a := h.thnz
  have b := (h.pow (by decide : 0 < 4)).neg.thnz
  have c := g.trnz
  have d := (h.pow (by decide : 0 < 2)).neg.trnz
  have := h.nz
  rw [H,h.a0,h.b0,h.w0,mul_div_cancel_left₀ _ a,mul_div_cancel_left₀ _ b,
    show cc q 0/(q*tr (q^8))=mockChi10 (q^8)/q^2 by
      field_simp
      linear_combination h.c0] at u
  rw [h.thetaPhi,(h.pow (by decide : 0 < 2)).neg.tpsi]
  field_simp at u
  linear_combination u

-- Normal convergence on closed subdisks, for continuation of the cleared identity.
private lemma mockAnalytic (a : ℂ → ℂ) (ha : Differentiable ℂ a)
    (na : ∀ z, ‖a z‖=‖z‖) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖=1)
    (d : ℕ) (hd : 0 < d) (e l : ℕ → ℕ) (he : ∀ i, i ≤ e i)
    (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun z => ∑' n, c n*z^(e n)/qPoch (a z) (z^d) (l n)) q := by
  obtain ⟨r,hr,hr1⟩ := exists_between hq
  have rp := lt_of_le_of_lt (norm_nonneg _) hr
  have dr : Disk (r:ℂ) := ⟨by exact_mod_cast rp.ne',by simpa [Complex.norm_real,abs_of_pos rp]⟩
  have g := dr.pow hd
  obtain ⟨B,hb⟩ := ((g.plim (r:ℂ)).inv₀ (g.pnz dr.lt)).norm.bddAbove_range
  have bn : 0 ≤ B := (norm_nonneg _).trans (hb ⟨0,rfl⟩)
  let u := Metric.ball (0:ℂ) r
  have sm (z : ℂ) (hz : z ∈ u) : ‖z‖ ≤ r := (show ‖z‖ < r by simpa [u] using hz).le
  have bound (z : ℂ) (hz : z ∈ u) (m : ℕ) :
      ‖qPoch (r:ℂ) ((r:ℂ)^d) m‖ ≤ ‖qPoch (a z) (z^d) m‖ := by
    unfold qPoch
    rw [norm_prod,norm_prod]
    refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
    have pr : r*(r^d)^i < 1 :=
      (mul_le_of_le_one_right rp.le (pow_le_one₀ (by positivity)
        (pow_le_one₀ rp.le hr1.le))).trans_lt hr1
    have eq : ‖(1:ℂ)-(r:ℂ)*((r:ℂ)^d)^i‖=1-r*(r^d)^i := by
      rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,
        ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [eq]
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_one,norm_mul,na,norm_pow,norm_pow]
    gcongr <;> exact sm z hz
  have pos (z : ℂ) (hz : z ∈ u) (m : ℕ) : 0 < ‖qPoch (a z) (z^d) m‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => g.fac dr.lt i))
      (bound z hz m)
  have diff : DifferentiableOn ℂ (fun z => ∑' n, c n*z^(e n)/qPoch (a z) (z^d) (l n)) u := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one rp.le hr1).mul_right B) (fun n => ?_) Metric.isOpen_ball ?_
    · apply DifferentiableOn.div
      · fun_prop
      · unfold qPoch
        fun_prop
      exact fun z hz => norm_pos_iff.mp (pos z hz _)
    intro n z hz
    rw [norm_div,norm_mul,hc,one_mul,norm_pow,div_eq_mul_inv]
    refine mul_le_mul ((pow_le_pow_of_le_one (norm_nonneg z)
      ((sm z hz).trans hr1.le) (he n)).trans (pow_le_pow_left₀ (norm_nonneg _) (sm z hz) n))
      ?_ (by positivity) (by positivity)
    have v : ‖(qPoch (r:ℂ) ((r:ℂ)^d) (l n))⁻¹‖ ≤ B := hb ⟨l n,rfl⟩
    rw [norm_inv] at v
    have p : 0 < ‖qPoch (r:ℂ) ((r:ℂ)^d) (l n)‖ :=
      norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => g.fac dr.lt i)
    exact (inv_anti₀ p (bound z hz (l n))).trans v
  exact diff.analyticOnNhd Metric.isOpen_ball q (by simpa [u])

private lemma thetaAnalytic {ι : Type} (c : ι → ℂ) (hc : ∀ n, ‖c n‖=1) (e : ι → ℕ)
    (hs : ∀ r : ℝ, 0 < r → r < 1 → Summable fun i => r^(e i)) (hq : ‖q‖ < 1) :
    AnalyticAt ℂ (fun z => ∑' n, c n*z^(e n)) q := by
  obtain ⟨r,hr,hr1⟩ := exists_between hq
  have rp := lt_of_le_of_lt (norm_nonneg _) hr
  have diff : DifferentiableOn ℂ (fun z => ∑' n, c n*z^(e n)) (Metric.ball (0:ℂ) r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (hs r rp hr1)
      (fun n => by fun_prop) Metric.isOpen_ball ?_
    intro n z hz
    rw [norm_mul,hc,one_mul,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (show ‖z‖ < r by simpa using hz).le _
  exact diff.analyticOnNhd Metric.isOpen_ball q (by simpa)

private lemma trile (i : ℕ) : i ≤ i*(i+1)/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) i]

private lemma anaPhi (hq : ‖q‖ < 1) : AnalyticAt ℂ mockPhi10 q := by
  unfold mockPhi10
  simpa using mockAnalytic id differentiable_id (fun _ => rfl) (fun _ => 1)
    (fun _ => norm_one) 2 (by decide) (fun i => i*(i+1)/2) (fun n => n+1) trile hq

private lemma anaPsi (hq : ‖q‖ < 1) : AnalyticAt ℂ mockPsi10 q := by
  unfold mockPsi10
  simpa using mockAnalytic id differentiable_id (fun _ => rfl) (fun _ => 1)
    (fun _ => norm_one) 2 (by decide) (fun i => (i+1)*(i+2)/2) (fun n => n+1)
    (fun i => (Nat.le_succ i).trans (trile _)) hq

private lemma anaChi (hq : ‖q‖ < 1) : AnalyticAt ℂ mockChi10 q := by
  unfold mockChi10
  simpa using mockAnalytic (fun z => -z) (by fun_prop) norm_neg
    (fun n => (-1)^n) (by intro n; simp [norm_pow]) 1 (by decide)
    (fun i => (i+1)^2) (fun n => 2*n+1) (fun i => by nlinarith) hq

private lemma anaTpsi (hq : ‖q‖ < 1) : AnalyticAt ℂ thetaPsi q := by
  unfold thetaPsi
  simpa using thetaAnalytic (fun _ => 1) (fun _ => norm_one)
    (fun i : ℕ => i*(i+1)/2) (fun r hr hr1 =>
      (summable_geometric_of_lt_one hr.le hr1).of_nonneg_of_le
        (fun _ => by positivity) (fun i => pow_le_pow_of_le_one hr.le hr1.le (trile i))) hq

private lemma thetaInt (e : ℤ → ℕ) (he : ∀ i, i.natAbs ≤ e i) (r : ℝ) (hr : 0 < r)
    (hr1 : r < 1) : Summable fun i => r^(e i) := by
  have a := summable_geometric_of_lt_one hr.le hr1
  have b : Summable fun j : ℤ => r^j.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro a a
  exact b.of_nonneg_of_le (fun _ => by positivity)
    (fun i => pow_le_pow_of_le_one hr.le hr1.le (he i))

private lemma anaTphi (hq : ‖q‖ < 1) : AnalyticAt ℂ thetaPhi q := by
  unfold thetaPhi
  simpa using thetaAnalytic (fun _ => 1) (fun _ => norm_one)
    (fun i : ℤ => i.natAbs^2) (thetaInt _ (fun i => Nat.le_self_pow (by decide) _)) hq

private lemma anaH (hq : ‖q‖ < 1) : AnalyticAt ℂ ch11H q := by
  refine thetaAnalytic s ns (fun i => (i*(5*i+3)/2).toNat) (thetaInt _ ?_) hq
  intro i
  have a : 2*|i| ≤ i*(5*i+3) := by
    rcases le_or_gt 0 i with h|h
    · rw [abs_of_nonneg h]; nlinarith
    rw [abs_of_nonpos h.le]; nlinarith [show i ≤ -1 by omega]
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  omega

private def lhs (z : ℂ) :=
  (z^2*mockPhi10 z-z*mockPsi10 (-(z^4))+mockChi10 (z^8))*thetaPsi (-(z^2))
private def rhs (z : ℂ) := z^2*thetaPhi z*ch11H (-(z^2))

private lemma anaBoth (hq : ‖q‖ < 1) : AnalyticAt ℂ lhs q ∧ AnalyticAt ℂ rhs q := by
  have p (n : ℕ) (hn : 0 < n) : ‖q^n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hn.ne'
  have a := anaPhi hq
  have b := anaPsi (q := -(q^4)) (by rw [norm_neg];exact p 4 (by decide))
  have c := anaChi (p 8 (by decide))
  have d := anaTphi hq
  have e := anaTpsi (q := -(q^2)) (by rw [norm_neg];exact p 2 (by decide))
  have f := anaH (q := -(q^2)) (by rw [norm_neg];exact p 2 (by decide))
  have z : AnalyticAt ℂ (fun w : ℂ => w) q := analyticAt_id
  have bp := b.comp (f := fun w : ℂ => -(w^4)) (x := q) (z.pow 4).neg
  have cp := c.comp (f := fun w : ℂ => w^8) (x := q) (z.pow 8)
  have ep := e.comp (f := fun w : ℂ => -(w^2)) (x := q) (z.pow 2).neg
  have fp := f.comp (f := fun w : ℂ => -(w^2)) (x := q) (z.pow 2).neg
  exact ⟨((((z.pow 2).mul a).sub (z.mul bp)).add cp).mul ep, ((z.pow 2).mul d).mul fp⟩

private lemma continuation (hq : ‖q‖ < 1) : lhs q = rhs q := by
  let u := Metric.ball (0:ℂ) 1
  have a : AnalyticOnNhd ℂ lhs u := fun z hz => (anaBoth (q := z) (by simpa [u] using hz)).1
  have b : AnalyticOnNhd ℂ rhs u := fun z hz => (anaBoth (q := z) (by simpa [u] using hz)).2
  apply a.eqOn_of_preconnected_of_frequently_eq b (convex_ball (0:ℂ) 1).isPreconnected
    (z₀ := 0) (by simp [u]) _ (by simpa [u] using hq)
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/4))] with z hz he
  have hl : ‖z‖ < 1/4 := by simpa using he
  exact Disk.small ⟨hz, by linarith⟩ hl

theorem solution(q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    mockPhi10 q - q⁻¹ * mockPsi10 (-(q ^ 4)) + (q ^ 2)⁻¹ * mockChi10 (q ^ 8) =
      thetaPhi q * ch11H (-(q ^ 2)) / thetaPsi (-(q ^ 2)) := by
  have h : Disk q := ⟨hq0,hq⟩
  have g := (h.pow (by decide : 0 < 2)).neg
  have hn : thetaPsi (-(q^2)) ≠ 0 := g.tpsi.trans_ne g.trnz
  apply (eq_div_iff hn).mpr
  have e := continuation hq
  unfold lhs rhs at e
  field_simp
  linear_combination e
