-- Prove2me | solution 1 for RamanujanLostNotebook.PartV.theorem_9_7_2
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T07:09:58.672735+00:00
-- url     : https://prove2.me/submissions/f08ec66c-577b-440e-8c3b-6369a63fd933

import Mathlib
import Definitions.hex_98.hex_ca.Def_RamanujanLostNotebook_PartV_shared_mockPsi10
import Definitions.hex_91.hex_4a.Def_RamanujanLostNotebook_PartV_shared_tenthA1
import Definitions.hex_bc.hex_53.Def_RamanujanLostNotebook_PartV_shared_tenthH

open RamanujanLostNotebook.PartV

open Filter hiding ker
open Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

private structure Disk (q : ℂ) : Prop where
  nz : q ≠ 0
  lt : ‖q‖ < 1

private abbrev P := qPochInf
private def J (q : ℂ) := P q q
private def sg (j : ℤ) : ℂ := (-1)^j
variable {q p x y z : ℂ}

private lemma Disk.pow (h : Disk q) {m : ℕ} (hm : 0 < m) : Disk (q^m) :=
  ⟨pow_ne_zero _ h.nz, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h.lt hm.ne'⟩
private lemma Disk.sq (h : Disk q) : Disk (q^2) := h.pow (by decide)
private lemma Disk.neg (h : Disk q) : Disk (-q) := ⟨neg_ne_zero.mpr h.nz, by simpa using h.lt⟩
private lemma Disk.pos (h : Disk q) : 0 < ‖q‖ := norm_pos_iff.mpr h.nz
private lemma Disk.ne (h : Disk q) : 1-q ≠ 0 :=
  sub_ne_zero.mpr fun e => h.lt.ne (e ▸ norm_one : ‖q‖ = 1)
private lemma Disk.fac (h : Disk q) (hx : Disk x) (n : ℕ) : 1-x*q^n ≠ 0 := by
  apply Disk.ne
  refine ⟨mul_ne_zero hx.nz (pow_ne_zero _ h.nz), ?_⟩
  rw [norm_mul,norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) h.lt.le)) hx.lt

private lemma ps (a q : ℂ) (n : ℕ) :
    qPoch a q (n+1) = qPoch a q n * (1-a*q^n) := Finset.prod_range_succ _ _
private lemma Disk.pm (h : Disk q) (a : ℂ) : Multipliable fun i : ℕ => 1-a*q^i := by
  simp only [sub_eq_add_neg]
  exact multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one h.lt).mul_left a).neg.norm)
private lemma Disk.plim (h : Disk q) (a : ℂ) :
    Tendsto (qPoch a q) atTop (𝓝 (P a q)) := (h.pm a).hasProd.tendsto_prod_nat
private lemma Disk.pnz (h : Disk q) (hx : Disk x) : P x q ≠ 0 := by
  simp only [P,qPochInf,sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (fun i => by simpa [sub_eq_add_neg] using h.fac hx i)
    (((summable_geometric_of_norm_lt_one h.lt).mul_left x).neg.norm)
private lemma Disk.jnz (h : Disk q) : J q ≠ 0 := h.pnz h
private lemma Disk.split (h : Disk q) (a : ℂ) :
    P a q = P a (q^2) * P (a*q) (q^2) := by
  apply HasProd.tprod_eq
  apply HasProd.even_mul_odd
  · simp only [pow_mul]; exact (h.sq.pm a).hasProd
  · simp only [pow_succ' q (2*_ : ℕ),pow_mul,← mul_assoc]; exact (h.sq.pm (a*q)).hasProd

private lemma zp (r : ℂ) (a : ℕ) (j : ℤ) : (r^a)^j = r^((a:ℤ)*j) := by
  rw [zpow_mul,zpow_natCast]
private lemma sg_add (i j : ℤ) : sg (i+j) = sg i * sg j := zpow_add₀ (by norm_num) _ _
private lemma sg_neg (i : ℤ) : sg (-i) = sg i := by
  simp only [sg,zpow_neg,← inv_zpow,inv_neg,inv_one]
private lemma sg_s (i : ℤ) : sg (i+1) = -sg i := by rw [sg_add]; simp [sg]
private lemma sg_n (i : ℤ) : ‖sg i‖ = 1 := by simp [sg,norm_zpow]
private lemma sg_sq (i : ℤ) : sg i * sg i = 1 := by
  rw [← sg_add,← two_mul,sg,zpow_mul]; norm_num

private lemma Disk.geo (h : Disk q) : Summable fun j : ℤ => ‖q‖ ^ |j| := by
  have ht := summable_geometric_of_lt_one (norm_nonneg q) h.lt
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using And.intro ht ht
private lemma Disk.gauss (h : Disk q) (a b c : ℤ) (ha : 0 < a) :
    Summable fun j : ℤ => ‖q‖ ^ (a*j^2+b*j+c) := by
  refine .of_nonneg_of_le (fun j => zpow_nonneg (norm_nonneg _) _)
    (f := fun j => ‖q‖ ^ (c-(|b|+1)^2) * ‖q‖ ^ |j|) (fun j => ?_) (h.geo.mul_left _)
  rw [← zpow_add₀ h.pos.ne']
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  have hh := neg_abs_le (b*j)
  rw [abs_mul] at hh
  nlinarith [sq_abs j,sq_nonneg (|j| - (|b|+1)),sq_nonneg (|b|+1),
    mul_le_mul_of_nonneg_right ha (sq_nonneg j),abs_nonneg j,
    mul_nonneg (abs_nonneg b) (abs_nonneg j)]

private lemma boundLim {f : ℕ → ℂ} {a : ℂ} (hf : Tendsto f atTop (𝓝 a)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖f n‖ ≤ B := by
  obtain ⟨B,hB⟩ := hf.norm.bddAbove_range
  exact ⟨B,(norm_nonneg _).trans (hB ⟨0,rfl⟩),fun n => hB ⟨n,rfl⟩⟩

private lemma smulB {ι : Type} {f g : ι → ℂ} {B : ℝ} (hf : Summable f)
    (hg : ∀ i, ‖g i‖ ≤ B) : Summable fun i => f i * g i := by
  apply (hf.norm.mul_right B).of_norm_bounded
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg i) (norm_nonneg _)

private lemma smulLim {f g : ℕ → ℂ} {l : ℂ} (hf : Summable f)
    (hg : Tendsto g atTop (𝓝 l)) : Summable fun i => f i*g i := by
  obtain ⟨_,_,hb⟩ := boundLim hg
  exact smulB hf hb

private lemma shift (f : ℤ → ℂ) (i : ℤ) : ∑' j, f (j+i) = ∑' j, f j :=
  (Equiv.addRight i).tsum_eq f

private lemma antiSum (f : ℤ → ℂ) (e : ℤ ≃ ℤ) (he : ∀ j, f (e j) = -f j) :
    ∑' j, f j = 0 := by
  have l := e.tsum_eq f
  simp_rw [he,tsum_neg] at l
  linear_combination -l/2

-- Both endpoints of the bilateral Bailey kernel are handled by zero extension.
private def Iq (q : ℂ) (i : ℤ) : ℂ := if 0 ≤ i then (qPoch q q i.toNat)⁻¹ else 0
private def K (q : ℂ) (n : ℕ) (j : ℤ) := Iq q (n+j) * Iq q (n-j)
private def M (q : ℂ) (n : ℕ) (a : ℤ → ℂ) := ∑' j, K q n j * a j

private lemma iNat (q : ℂ) (n : ℕ) : Iq q n = (qPoch q q n)⁻¹ := by simp [Iq]
private lemma Disk.ip (h : Disk q) (i : ℤ) : Iq q (i-1) = (1-q^i)*Iq q i := by
  by_cases hi : 0 < i
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = ((n+1 : ℕ) : ℤ) := ⟨(i-1).toNat, by omega⟩
    rw [hn,show ((n+1 : ℕ) : ℤ)-1 = n by omega,iNat,iNat,ps,zpow_natCast,pow_succ']
    have ht := h.fac h n
    field_simp
  by_cases he : i = 0
  · simp [he,Iq]
  simp [Iq,show ¬0 ≤ i by omega,show ¬1 ≤ i by omega]
private lemma Disk.inext (h : Disk q) (n : ℕ) :
    (1-q^(n+1))*Iq q (↑(n+1 : ℕ)) = Iq q n := by
  rw [← zpow_natCast,← h.ip,show ((n+1:ℕ):ℤ)-1 = n by omega]
private lemma Disk.ilim (h : Disk q) :
    Tendsto (fun n : ℕ => Iq q n) atTop (𝓝 (J q)⁻¹) := by
  simp_rw [iNat]
  exact (h.plim q).inv₀ h.jnz
private lemma Disk.ib (h : Disk q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖Iq q i‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := boundLim h.ilim
  refine ⟨B,hB,fun i => ?_⟩
  by_cases hi : 0 ≤ i
  · simpa [hi] using hb i.toNat
  simp [Iq,hi,hB]

private lemma ks (q : ℂ) (n : ℕ) (a : ℤ → ℂ) : Summable fun j => K q n j * a j := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) n)
  intro j hj
  rw [Finset.mem_Icc] at hj
  rcases lt_or_ge j (-(n : ℤ)) with h|h
  · simp [K,Iq,show ¬0 ≤ (n:ℤ)+j by omega]
  simp [K,Iq,show ¬j ≤ (n:ℤ) by omega]
private lemma m0 (q : ℂ) (a : ℤ → ℂ) : M q 0 a = a 0 := by
  unfold M
  rw [tsum_eq_single 0]
  · simp [K,Iq,qPoch]
  intro j hj
  rcases hj.lt_or_gt with h|h
  · simp [K,Iq,h.not_ge]
  simp [K,Iq,h.not_ge]
private lemma kneg (q : ℂ) (n : ℕ) (j : ℤ) : K q n (-j) = K q n j := by
  simp [K,sub_eq_add_neg,mul_comm]
private lemma mneg (q : ℂ) (n : ℕ) (a : ℤ → ℂ) : M q n (fun j => a (-j)) = M q n a := by
  unfold M
  rw [← (Equiv.neg ℤ).tsum_eq (fun j => K q n j * a j)]
  simp only [Equiv.neg_apply,kneg]

private lemma Disk.klim (h : Disk q) (i : ℤ) :
    Tendsto (fun n : ℕ => Iq q (n+i)) atTop (𝓝 (J q)⁻¹) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℤ)+i).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+i.natAbs)] with n hn using by omega
  refine (h.ilim.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  simp [show 0 ≤ (n : ℤ)+i by omega]
private lemma Disk.ml (h : Disk q) {a : ℤ → ℂ} (ha : Summable a) :
    Tendsto (fun n => M q n a) atTop (𝓝 ((J q)⁻¹ * (J q)⁻¹ * ∑' j, a j)) := by
  obtain ⟨B,hB,hb⟩ := h.ib
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (ha.norm.mul_left (B*B)) (fun j => ?_) ?_
  · simpa only [K,sub_eq_add_neg] using (((h.klim j).mul (h.klim (-j))).mul_const (a j))
  exact Eventually.of_forall fun n j => by
    simp only [K,norm_mul]
    gcongr <;> apply hb

private def tr (j : ℤ) := j*(j-1)/2
private lemma tr2 (j : ℤ) : 2*tr j = j*(j-1) := by
  unfold tr
  rcases Int.emod_two_eq_zero_or_one j with h|h
  · have e : j*(j-1) = 2*(j/2*(j-1)) := by rw [← mul_assoc,show 2*(j/2)=j by omega]
    omega
  have e : j*(j-1) = 2*(j*((j-1)/2)) := by
    rw [mul_left_comm,show 2*((j-1)/2)=j-1 by omega]
  omega
private lemma trs (j : ℤ) : tr (j+1) = tr j + j := by linarith [tr2 j,tr2 (j+1)]
private lemma trn (j : ℤ) : tr (-j) = tr (j+1) := by linarith [tr2 (-j),tr2 (j+1)]
private lemma trpos (j : ℤ) : 0 ≤ tr j := by
  rcases le_or_gt j 0 with hj|hj
  · nlinarith [tr2 j]
  nlinarith [tr2 j]
private def E (q : ℂ) (j : ℤ) := sg j * q^(tr j)
private def jac (p x : ℂ) (j : ℤ) := E p j * x^j
private lemma Disk.es (h : Disk q) (j : ℤ) : E q (j+1) = -q^j * E q j := by
  rw [E,E,sg_s,trs,zpow_add₀ h.nz]; ring
private lemma Disk.en (h : Disk q) (j : ℤ) : E q (-j) = q^j * E q j := by
  rw [E,E,sg_neg,trn,trs,zpow_add₀ h.nz]; ring
private lemma Disk.js (h : Disk p) (hx : x ≠ 0) (j : ℤ) :
    jac p x (j+1) = -x*p^j*jac p x j := by
  rw [jac,jac,h.es,zpow_add₀ hx,zpow_one]; ring
private lemma Disk.jn (h : Disk p) (_hx : x ≠ 0) (j : ℤ) :
    jac p x (-j) = jac p (p/x) j := by
  rw [jac,jac,h.en,zpow_neg,div_zpow]; ring

private def R (p : ℂ) (a b : ℕ) (f : ℤ → ℂ) := ∑' j, Iq p (a+j)*Iq p (b-j)*f j
private lemma rs (p : ℂ) (a b : ℕ) (f : ℤ → ℂ) :
    Summable fun j => Iq p (a+j)*Iq p (b-j)*f j := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(a : ℤ)) b)
  intro j hj
  rw [Finset.mem_Icc] at hj
  rcases lt_or_ge j (-(a : ℤ)) with h|h
  · simp [Iq,show ¬0 ≤ (a:ℤ)+j by omega]
  simp [Iq,show ¬j ≤ (b:ℤ) by omega]

private lemma Disk.rr (h : Disk p) (hx : x ≠ 0) (a b : ℕ) :
    (1-p^(a+b+1))*R p a (b+1) (jac p x) = (1-x*p^b)*R p a b (jac p x) := by
  unfold R
  rw [sub_mul 1 (x*p^b),one_mul]
  conv_rhs => rhs; rhs; rw [← shift _ (-1)]
  have hs := (rs p a b (jac p x)).comp_injective (i := fun j => j+(-1)) (by simp [Function.Injective])
  simp only [Function.comp_def] at hs
  rw [← tsum_mul_left,← tsum_mul_left,← (rs ..).tsum_sub (hs.mul_left _)]
  apply tsum_congr
  intro j
  have e := h.js hx (j-1)
  rw [sub_add_cancel] at e
  have u : p^b = p^((b:ℤ)+1-j)*p^(j-1) := by rw [← zpow_add₀ h.nz]; ring_nf; simp
  have v : p^(a+b+1) = p^((b:ℤ)+1-j)*p^((a:ℤ)+j) := by
    rw [← zpow_add₀ h.nz,show (b:ℤ)+1-j+(a+j)=↑(a+b+1:ℕ) by omega,zpow_natCast]
  simp only [Nat.cast_add,Nat.cast_one,← sub_eq_add_neg,
    show (b:ℤ)-(j-1)=b+1-j by ring,show (a:ℤ)+(j-1)=a+j-1 by ring,
    show (b:ℤ)-j=b+1-j-1 by ring]
  rw [h.ip,h.ip,u,v,e]
  ring

private lemma Disk.rflip (h : Disk p) (hx : x ≠ 0) (a b : ℕ) :
    R p a b (jac p x) = R p b a (jac p (p/x)) := by
  unfold R
  rw [← (Equiv.neg ℤ).tsum_eq (fun j => Iq p (a+j)*Iq p (b-j)*jac p x j)]
  apply tsum_congr
  intro j
  simp only [Equiv.neg_apply,h.jn hx,sub_neg_eq_add,← sub_eq_add_neg]
  ring

private lemma Disk.finiteJac (h : Disk p) (hx : x ≠ 0) (n : ℕ) :
    M p n (jac p x) = Iq p (↑(2*n:ℕ)) * qPoch x p n * qPoch (p/x) p n := by
  induction n with
  | zero => simp [m0,jac,E,sg,tr,qPoch,Iq]
  | succ n ih =>
    change R p (n+1) (n+1) _ = _
    change R p n n _ = _ at ih
    have e := h.rr (div_ne_zero h.nz hx) n n
    rw [← h.rflip hx,← h.rflip hx] at e
    have ne := (h.pow (show 0 < n+n+1 by omega)).ne
    have nf := (h.pow (show 0 < n+1+n+1 by omega)).ne
    apply mul_left_cancel₀ ne
    apply mul_left_cancel₀ nf
    rw [mul_left_comm _ _ (R ..),h.rr hx,mul_left_comm _ _ (R ..),e,ih,ps,ps]
    rw [show 2*(n+1)=n+1+n+1 by omega,
      show n+1+n=n+n+1 by omega,show 2*n=n+n by omega,
      ← h.inext (n+n),← h.inext (n+n+1)]
    ring

private lemma Disk.jacsum (h : Disk p) (hx : Disk x) (hy : Disk (p/x)) :
    Summable (jac p x) := by
  have s {u : ℂ} (hu : Disk u) : Summable fun n : ℕ => jac p u n := by
    apply (summable_geometric_of_lt_one (norm_nonneg u) hu.lt).of_norm_bounded
    intro n
    simp only [jac,E,norm_mul,norm_zpow,sg_n,one_mul,zpow_natCast,norm_pow]
    refine mul_le_of_le_one_left (pow_nonneg (norm_nonneg u) n) ?_
    simpa using zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le (trpos (n:ℤ))
  rw [summable_int_iff_summable_nat_and_neg]
  simp_rw [h.jn hx.nz]
  exact ⟨s hx,s hy⟩

private lemma Disk.jtp (h : Disk p) (hx : Disk x) (hy : Disk (p/x)) :
    ∑' j, jac p x j = J p * P x p * P (p/x) p := by
  have hs := h.ml (h.jacsum hx hy)
  simp_rw [h.finiteJac hx.nz] at hs
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have e := tendsto_nhds_unique hs (((h.ilim.comp ht).mul (h.plim x)).mul (h.plim (p/x)))
  have hj := h.jnz
  field_simp at e
  linear_combination e

private lemma Disk.theta (h : Disk p) (hx : Disk x) (hy : Disk y) (e : p=x*y) :
    ramanujanTheta (-x) (-y) = J p * P x p * P y p := by
  have u : p/x=y := by rw [e,mul_div_cancel_left₀ _ hx.nz]
  rw [← u,← h.jtp hx (u.symm ▸ hy)]
  rw [u]
  apply tsum_congr
  intro j
  rw [show j*(j+1)=(j+1)*(j+1-1) by ring]
  change (-x)^((tr (j+1)).toNat) * (-y)^((tr j).toNat) = _ -- (j+1)j = j(j+1)
  rw [← zpow_natCast,← zpow_natCast,Int.toNat_of_nonneg (trpos _),Int.toNat_of_nonneg (trpos _),
    trs,zpow_add₀ hx.neg.nz,mul_right_comm,← mul_zpow,neg_mul_neg,← e,
    show -x=(-1)*x by ring,mul_zpow]
  unfold jac E sg
  ring

private lemma Disk.phi (h : Disk q) :
    thetaPhi (-q) = J (q^2) * P q (q^2) * P q (q^2) := by
  rw [← h.sq.theta h h (by ring)]
  apply tsum_congr
  intro j
  rw [← pow_add]
  congr 1
  have a := trpos j
  have e : j*j=(↑(j.natAbs^2:ℕ):ℤ) := by rw [Nat.cast_pow,Int.natCast_natAbs,sq_abs]; ring
  have b := trpos (j+1)
  rw [show j*(j+1)=(j+1)*(j+1-1) by ring]
  change _ = (tr (j+1)).toNat + (tr j).toNat
  have u : tr (j+1)+tr j = j*j := by linarith [tr2 j,tr2 (j+1)]
  omega

private lemma Disk.esum (h : Disk p) : Summable (E p) := by
  apply (h.geo.mul_left ‖p‖⁻¹).of_norm_bounded
  intro i
  rw [E,norm_mul,sg_n,one_mul,norm_zpow,← zpow_neg_one,← zpow_add₀ h.pos.ne']
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  rcases le_or_gt i 0 with hi|hi
  · rw [abs_of_nonpos hi]; nlinarith [tr2 i,sq_nonneg (2*i+1)]
  rw [abs_of_pos hi]
  rcases le_or_gt i 1 with hi'|hi' <;> nlinarith [tr2 i]

private lemma Disk.ezero (_h : Disk p) : ∑' j, E p j = 0 := by
  apply antiSum _ (Equiv.subLeft (1:ℤ))
  intro j
  change E p (1-j) = _
  rw [E,E,show 1-j= -j+1 by ring,sg_s,sg_neg,
    show tr (-j+1)=tr j by linarith [tr2 (-j+1),tr2 j],neg_mul]

private lemma Disk.em (h : Disk p) (n : ℕ) : M p (n+1) (E p) = 0 := by
  have t := h.finiteJac (show (1:ℂ) ≠ 0 by norm_num) (n+1)
  have e : qPoch 1 p (n+1)=0 := by
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by simp)
  rw [show jac p 1=E p by funext i; simp [jac],e,mul_zero,zero_mul] at t
  exact t

private lemma Disk.kprev (h : Disk p) (n : ℕ) (j : ℤ) :
    K p n j = K p (n+1) j * ((1-p^(n+1)*p^j)*(1-p^(n+1)*p^(-j))) := by
  unfold K
  rw [show (n:ℤ)+j = ((n+1:ℕ):ℤ)+j-1 by omega,
    show (n:ℤ)-j = ((n+1:ℕ):ℤ)-j-1 by omega,h.ip,h.ip,
    sub_eq_add_neg _ j,zpow_add₀ h.nz,zpow_add₀ h.nz,zpow_natCast]
  ring

private lemma Disk.denom (h : Disk p) (hx : Disk x) (hy : Disk (p/x)) (j : ℤ) :
    1-x*p^j ≠ 0 := by
  rcases le_or_gt 0 j with hj|hj
  · simpa only [← zpow_natCast,Int.toNat_of_nonneg hj] using h.fac hx j.toNat
  intro e
  apply h.fac hy (-j-1).toNat
  have t := sub_eq_zero.mp e
  have hn := hx.nz
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_sub₀ h.nz,zpow_neg,zpow_one]
  have hp := h.nz
  field_simp
  linear_combination -t

private lemma Disk.kSum (h : Disk p) (hx : Disk x) (_hy : Disk (p/x))
    (hz : Disk z) (hw : Disk (p/z)) :
    Summable fun j : ℤ => z^j / (1-x*p^j) := by
  have hl := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.lt
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simp only [zpow_natCast,div_eq_mul_inv]
    exact smulLim (summable_geometric_of_norm_lt_one hz.lt)
      ((tendsto_const_nhds.sub (hl.const_mul x)).inv₀ (by simp))
  have eq (n : ℕ) : z^(-(n:ℤ))/(1-x*p^(-(n:ℤ))) = (p/z)^n * (p^n-x)⁻¹ := by
    rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,div_pow]
    have hp := h.nz
    have hn := hz.nz
    rw [show 1-x*(p^n)⁻¹=(p^n-x)/p^n by field_simp]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  simp_rw [eq]
  exact smulLim (summable_geometric_of_norm_lt_one hw.lt)
    ((hl.sub_const x).inv₀ (by simpa using hx.nz))

private def ker (p x : ℂ) (i : ℤ) := (1-x*p^i)⁻¹

private lemma Disk.kBound (h : Disk p) (hx : Disk x) :
    ∃ B : ℝ, ∀ j, ‖ker p x j‖ ≤ B := by
  have hl := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.lt
  obtain ⟨B,_,hb⟩ := boundLim ((tendsto_const_nhds.sub (hl.const_mul x)).inv₀
    (show (1:ℂ)-x*0≠0 by simp))
  obtain ⟨C,_,hc⟩ := boundLim (hl.div (hl.sub_const x) (by simpa using hx.nz))
  refine ⟨max B C,fun i => ?_⟩
  rcases le_total 0 i with hi|hi
  · apply le_max_of_le_left
    simpa [ker,← zpow_natCast,Int.toNat_of_nonneg hi] using hb i.toNat
  apply le_max_of_le_right
  have e : ker p x i = p^(-i).toNat/(p^(-i).toNat-x) := by
    rw [ker,← zpow_natCast,Int.toNat_of_nonneg (by omega),
      show 1-x*p^i = (p^(-i)-x)/p^(-i) by rw [sub_div,div_self (zpow_ne_zero _ h.nz),
        zpow_neg,div_inv_eq_mul],inv_div]
  rw [e]
  exact hc _

private def coeffK (p x r : ℂ) (m : ℤ) := ∑' j, E r j * ker p x (m-j)

-- Finite partial fractions, then dominated convergence at the central coefficient.
private lemma Disk.recip (h : Disk p) (hx : Disk x) (hy : Disk (p/x)) :
    coeffK p x p 0 * (P x p * P (p/x) p) = J p ^ 2 := by
  let a := fun j => E p j * ker p x (0-j)
  have step (n : ℕ) :
      M p n a = (1-x*p^(n+1))*(1-p/x*p^n)*M p (n+1) a := by
    have e := h.em n
    have e' : M p (n+1) (fun j => E p (-j)) = 0 := by rw [mneg,e]
    have r : M p n a - (1-x*p^(n+1))*(1-p/x*p^n)*M p (n+1) a =
        p^(n+1)*(x⁻¹*M p (n+1) (E p)-M p (n+1) (fun j => E p (-j))) := by
      unfold M
      rw [← tsum_mul_left,← (ks ..).tsum_sub ((ks ..).mul_left _),
        ← tsum_mul_left,← ((ks ..).mul_left _).tsum_sub (ks ..),← tsum_mul_left]
      apply tsum_congr
      intro j
      have ht := h.denom hx hy (-j)
      have hz := zpow_ne_zero j h.nz
      rw [zpow_neg] at ht
      simp only [a,ker,zero_sub,h.kprev n,h.en,zpow_neg]
      rw [show p/x*p^n=p^(n+1)/x by rw [pow_succ']; ring]
      have hn := hx.nz
      have hne : p^j-x ≠ 0 := by
        intro he
        apply ht
        rw [← sub_eq_zero.mp he,mul_inv_cancel₀ hz,sub_self]
      field_simp
      ring
    rw [e,e'] at r
    linear_combination r
  have eq (n : ℕ) : M p n a * (qPoch x p (n+1) * qPoch (p/x) p n) = 1 := by
    induction n with
    | zero =>
      simp [m0,a,ker,E,sg,tr,qPoch,hx.ne]
    | succ n ih =>
      rw [step] at ih
      rw [ps x,ps (p/x)]
      linear_combination ih
  obtain ⟨B,hB⟩ := h.kBound hx
  have hl := (h.ml (smulB h.esum (g := fun j => ker p x (0-j)) (fun j => hB _))).mul
    (((h.plim x).comp (tendsto_add_atTop_nat 1)).mul (h.plim (p/x)))
  change Tendsto (fun n => M p n a * (qPoch x p (n+1) * qPoch (p/x) p n)) _ _ at hl
  simp_rw [eq] at hl
  have t := tendsto_nhds_unique hl tendsto_const_nhds
  have hj := h.jnz
  unfold coeffK
  field_simp at t
  linear_combination t

private def Kr (p x z : ℂ) := ∑' j : ℤ, z^j/(1-x*p^j)
private lemma Disk.convK (h : Disk p) (hx : Disk x) (hy : Disk (p/x))
    (hz : Disk z) (hw : Disk (p/z)) {r : ℂ} (hr : Disk r) (hv : Disk (r/z)) :
    Summable (fun m : ℤ => coeffK p x r m * z^m) ∧
    (∑' m : ℤ, coeffK p x r m * z^m) = Kr p x z * (J r * P z r * P (r/z) r) := by
  let f := fun j : ℤ => z^j/(1-x*p^j)
  let e : ℤ × ℤ ≃ ℤ × ℤ := {
    toFun := fun v => (v.1-v.2,v.2)
    invFun := fun v => (v.1+v.2,v.2)
    left_inv := by intro v; simp
    right_inv := by intro v; simp }
  have hf : Summable f := h.kSum hx hy hz hw
  have hg := hr.jacsum hz hv
  have hs := (summable_mul_of_summable_norm hf.norm hg.norm).comp_injective e.injective
  have eq (m : ℤ) : (∑' j, f (m-j)*jac r z j) = coeffK p x r m * z^m := by
    rw [coeffK,← tsum_mul_right]
    apply tsum_congr
    intro j
    unfold f jac ker
    rw [zpow_sub₀ hz.nz]
    have hn := zpow_ne_zero j hz.nz
    simp only [div_eq_mul_inv]
    field_simp
  simp only [Function.comp_def] at hs
  have u : Summable fun m : ℤ => ∑' j, f (m-j)*jac r z j := hs.prod
  simp_rw [eq] at u
  refine ⟨u,?_⟩
  rw [← hr.jtp hz hv,Kr,tsum_mul_tsum_of_summable_norm hf.norm hg.norm,
    ← e.tsum_eq,hs.tsum_prod]
  exact tsum_congr fun m => (eq m).symm

private lemma Disk.kstep (h : Disk p) (hx : Disk x) (hy : Disk (p/x)) (m : ℤ) :
    coeffK p x p (m+1) = -x*p^m*coeffK p x p m := by
  obtain ⟨_,hb⟩ := h.kBound hx
  have hs := smulB h.esum (g := fun j => ker p x (m-j)) (fun j => hb _)
  have ht := h.esum.comp_injective (i := fun j => j+1) (by simp [Function.Injective])
  simp only [Function.comp_def] at ht
  unfold coeffK
  rw [← shift _ 1]
  conv_rhs => rw [← add_zero (_*_)]
  rw [← h.ezero,← shift (E p) 1,← tsum_mul_left,← (hs.mul_left _).tsum_add ht]
  apply tsum_congr
  intro j
  rw [add_sub_add_right_eq_sub,h.es]
  have he : x*p^m = p^j*(x*p^(m-j)) := by
    rw [mul_left_comm,← zpow_add₀ h.nz,show j+(m-j)=m by ring]
  rw [neg_mul x,he,ker]
  have hn := h.denom hx hy (m-j)
  field_simp
  ring

private lemma Disk.kronecker (h : Disk p) (hx : Disk x) (hy : Disk (p/x))
    (hz : Disk z) (hw : Disk (p/z)) :
    Kr p x z * (J p * P z p * P (p/z) p) * (P x p * P (p/x) p) =
      J p ^ 2 * ∑' j, jac p (x*z) j := by
  have eq (m : ℤ) : coeffK p x p m = coeffK p x p 0 * jac p x m := by
    induction m using Int.induction_on with
    | zero => simp [jac,E,sg,tr]
    | succ n ih => rw [h.kstep hx hy,ih,h.js hx.nz]; ring
    | pred n ih =>
      apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hx.nz) (zpow_ne_zero _ h.nz)
        : -x*p^(-(n:ℤ)-1) ≠ 0)
      rw [← h.kstep hx hy,mul_left_comm,← h.js hx.nz,sub_add_cancel,ih]
  rw [← (h.convK hx hy hz hw h hw).2,← tsum_mul_right,← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [eq,← h.recip hx hy,jac,jac,mul_zpow]
  ring

private lemma Disk.ep (h : Disk p) (j : ℤ) :
    E (p^2) j * p^j = (-p)^(j.natAbs^2) := by
  have e : sg j = (-1:ℂ)^(j.natAbs^2) := by
    rw [← zpow_natCast,Nat.cast_pow,Int.natCast_natAbs,sq_abs,
      show j^2=2*tr j+j by linarith [tr2 j],← sg,sg_add,two_mul,sg_add,sg_sq,one_mul]
  rw [show -p=(-1)*p by ring,mul_pow,← e,E,zp,mul_assoc,← zpow_add₀ h.nz,
    ← zpow_natCast p (j.natAbs^2),Nat.cast_pow,Int.natCast_natAbs,sq_abs]
  rw [show (↑(2:ℕ):ℤ)*tr j+j=j^2 by norm_num; linarith [tr2 j]]

private lemma Disk.kstep2 (h : Disk p) (hx : Disk x) (hy : Disk (p/x)) (m : ℤ) :
    coeffK p x (p^2) (m+1) = -(x*p^m)^2*coeffK p x (p^2) m -
      x*p^m*thetaPhi (-p) := by
  obtain ⟨_,hb⟩ := h.kBound hx
  have hs := smulB h.sq.esum (g := fun j => ker p x (m-j)) (fun j => hb _)
  have ht := h.sq.esum.comp_injective (i := fun j => j+1) (by simp [Function.Injective])
  simp only [Function.comp_def] at ht
  have hr : Summable fun j => E (p^2) j * p^j := h.sq.jacsum h
    (by rwa [show p^2/p=p by have := h.nz; field_simp])
  unfold coeffK thetaPhi
  simp_rw [← h.ep]
  rw [← shift _ 1]
  conv_rhs => rw [← add_zero (_-_)]
  rw [← h.sq.ezero,← shift (E (p^2)) 1,← tsum_mul_left,← tsum_mul_left,
    ← (hs.mul_left _).tsum_sub (hr.mul_left _),← ((hs.mul_left _).sub (hr.mul_left _)).tsum_add ht]
  apply tsum_congr
  intro j
  have he : x*p^m = p^j*(x*p^(m-j)) := by
    rw [mul_left_comm,← zpow_add₀ h.nz,show j+(m-j)=m by ring]
  rw [add_sub_add_right_eq_sub,h.sq.es,he,ker,show (p^2)^j=(p^j)^2 by
    rw [zp, mul_comm (↑(2:ℕ):ℤ),zpow_mul,zpow_natCast]]
  have hn := h.denom hx hy (m-j)
  field_simp
  ring

-- Solve a bilateral first-order recurrence with its value prescribed at zero.
-- The two cones select the convergent geometric expansion on each side.
private def edge (k i : ℤ) : ℂ :=
  (if 0 ≤ k then 1 else 0) - (if i < 0 then 1 else 0)
private def cone (r y b : ℂ) (k i : ℤ) :=
  jac r y k * r^k * (edge k i * (b*r^k)^i)

private lemma Disk.cones (h : Disk p) (hy : Disk y) (hu : Disk (p/y))
    (hb : Disk z) (hv : Disk (p/z)) :
    Summable (Function.uncurry (cone p y z)) := by
  let f := fun k : ℤ => jac p y k * p^k
  have hf : Summable f := by
    have t := ((h.jacsum hy hu).comp_injective (i := fun j => j+1)
      (by simp [Function.Injective])).mul_left (-y)⁻¹
    refine t.congr fun j => ?_
    simp only [Function.comp_apply,h.js hy.nz,f]
    have := hy.nz
    field_simp
  apply (hf.norm.mul_of_nonneg (hb.geo.add hv.geo) (fun j => norm_nonneg _)
    (fun i => by dsimp; positivity)).of_norm_bounded
  rintro ⟨k,i⟩
  change ‖f k * (edge k i * (z*p^k)^i)‖ ≤ ‖f k‖ * (‖z‖^|i| + ‖p/z‖^|i|)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rcases le_or_gt 0 k with hk|hk <;> rcases le_or_gt 0 i with hi|hi
  · simp only [edge,if_pos hk,if_neg hi.not_gt,sub_zero,one_mul,abs_of_nonneg hi]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [norm_zpow,norm_mul,norm_zpow]
    refine zpow_le_zpow_left₀ hi (by positivity) ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      simpa using zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le hk)
  · simp only [edge,if_pos hk,if_pos hi,sub_self,zero_mul,norm_zero]; positivity
  · simp only [edge,if_neg hk.not_ge,if_neg hi.not_gt,sub_self,zero_mul,norm_zero]; positivity
  · simp only [edge,if_neg hk.not_ge,if_pos hi,zero_sub,neg_mul,one_mul,norm_neg,abs_of_neg hi]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [show i = -(-i) by ring] -- invert the geometric ratio
    rw [zpow_neg,← inv_zpow,neg_neg,norm_zpow]
    refine zpow_le_zpow_left₀ (by omega) (norm_nonneg _) ?_
    rw [mul_inv_rev,← zpow_neg,norm_mul,norm_zpow,norm_inv,norm_div,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le (show 1 ≤ -k by omega)

private lemma Disk.cshift (h : Disk p) (hy : Disk y) (z : ℂ) (m k : ℤ) :
    cone p y z (k+1) (m+1-1-(k+1)) =
      -y*p^m*cone p y z k (m-1-k) + (if k = -1 then z^m else 0) := by
  let i := m-1-k
  have eq : jac p y (k+1)*p^(k+1)*(z*p^(k+1))^i =
      -y*p^m*(jac p y k*p^k*(z*p^k)^i) := by
    rw [h.js hy.nz,zpow_add₀ h.nz,← mul_assoc z,mul_zpow,zpow_one,
      show p^m=p^k*p*p^i by
        rw [show p^k*p=p^(k+1) by rw [zpow_add₀ h.nz,zpow_one],← zpow_add₀ h.nz]
        dsimp [i]; ring_nf]
    ring
  rw [cone,cone,show m+1-1-(k+1)=m-1-k by ring,
    mul_left_comm _ (edge (k+1) _),eq,mul_left_comm _ (edge k _)]
  by_cases hk : k = -1
  · have t : jac p y (k+1)*p^(k+1)*(z*p^(k+1))^i = z^m := by
      subst k; simp [i,jac,E,sg,tr,sub_eq_add_neg]
    rw [eq] at t
    rw [if_pos hk,show edge (k+1) (m-1-k) = 1 + edge k (m-1-k) by
      subst k; norm_num [edge]; ring]
    dsimp [i] at *
    linear_combination t
  rw [if_neg hk,add_zero,show edge (k+1) (m-1-k) = edge k (m-1-k) by
    simp only [edge,show (0 ≤ k+1) = (0 ≤ k) by apply propext; omega]]
  ring

private lemma Disk.solve (h : Disk p) (hy : Disk y) (hu : Disk (p/y))
    (hb : Disk z) (hv : Disk (p/z)) (a : ℂ) (f : ℤ → ℂ)
    (step : ∀ m, f (m+1) = -y*p^m*f m - a*z^m) :
    (∑' m, f m) = (J p * P y p * P (p/y) p) * f 0 -
      a * ∑' k, jac p y k * p^k * ker p z k := by
  let c := cone p y z
  have hs : Summable (Function.uncurry c) := h.cones hy hu hb hv
  let e : ℤ × ℤ ≃ ℤ × ℤ := {
    toFun := fun v => (v.2,v.1-1-v.2)
    invFun := fun v => (v.2+1+v.1,v.1)
    left_inv := by rintro ⟨i,j⟩; simp; ring
    right_inv := by rintro ⟨i,j⟩; simp; ring }
  have ht := hs.comp_injective e.injective
  change Summable (fun v : ℤ × ℤ => c v.2 (v.1-1-v.2)) at ht
  let u := fun m : ℤ => ∑' k, c k (m-1-k)
  have us (m : ℤ) : u (m+1) = -y*p^m*u m + z^m := by
    have sm : Summable (fun k => c k (m-1-k)) := ht.prod_factor m
    have si : Summable (fun k : ℤ => if k = -1 then z^m else (0:ℂ)) :=
      (hasSum_ite_eq _ _).summable
    calc
      _ = ∑' k, cone p y z (k+1) (m+1-1-(k+1)) := (shift (fun k => c k (m+1-1-k)) 1).symm
      _ = ∑' k, (-y*p^m*c k (m-1-k) + if k = -1 then z^m else 0) :=
        tsum_congr (h.cshift hy z m)
      _ = _ := by rw [((sm.mul_left _).tsum_add si),tsum_mul_left,tsum_ite_eq]
  have u0 : u 0 = 0 := by
    suffices h0 : ∀ k : ℤ, c k (0-1-k) = 0 by simp only [u,h0,tsum_zero]
    intro k
    have he : edge k (0-1-k) = 0 := by unfold edge; split_ifs <;> first | omega | ring
    simp only [c,cone,he,zero_mul,mul_zero]
  have id (m : ℤ) : f m = jac p y m * f 0 - a*u m := by
    induction m using Int.induction_on with
    | zero => simp [u0,jac,E,sg,tr]
    | succ n ih => rw [step,ih,h.js hy.nz,us]; ring
    | pred n ih =>
      have r := step (-(n:ℤ)-1)
      rw [sub_add_cancel,ih] at r
      have t := us (-(n:ℤ)-1)
      have v := h.js hy.nz (-(n:ℤ)-1)
      rw [sub_add_cancel] at t v
      rw [t,v] at r
      apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hy.nz)
        (zpow_ne_zero (-(n:ℤ)-1) h.nz))
      linear_combination -r
  have row (k : ℤ) : ∑' i, c k i = jac p y k * p^k * ker p z k := by
    have ss : Summable (c k) := hs.prod_factor k
    have t : (1-z*p^k)*(∑' i, c k i) = jac p y k * p^k := by
      rw [sub_mul,one_mul]
      conv_lhs => lhs; rw [← shift _ 1]
      have sh := ss.comp_injective (i := fun i => i+1) (by simp [Function.Injective])
      simp only [Function.comp_def] at sh
      rw [← tsum_mul_left,← sh.tsum_sub (ss.mul_left _),
        ← (hasSum_ite_eq (-1:ℤ) (jac p y k*p^k)).tsum_eq]
      apply tsum_congr
      intro i
      by_cases hi : i = -1
      · subst i
        have hn := mul_ne_zero hb.nz (zpow_ne_zero k h.nz)
        have hz := hb.nz
        have hp := h.nz
        simp only [c,cone,edge,neg_add_cancel,lt_self_iff_false,↓reduceIte,zpow_zero,
          zpow_neg_one,show (-1:ℤ)<0 by decide]
        field_simp
        ring
      simp only [c,cone,edge,show (i+1 < 0) = (i < 0) by simp; omega,if_neg hi,
        zpow_add₀ (mul_ne_zero hb.nz (zpow_ne_zero k h.nz)),zpow_one]
      ring
    rw [ker,← t]
    have := h.denom hb hv k
    field_simp
  have eq : ∑' m, u m = ∑' k, jac p y k * p^k * ker p z k := by
    simp_rw [← row]
    exact ht.tsum_prod.symm.trans ((e.tsum_eq (Function.uncurry c)).trans hs.tsum_prod)
  rw [show (∑' m, f m) = ∑' m, (jac p y m * f 0 - a*u m) from tsum_congr id]
  have su : Summable u := ht.prod
  rw [((h.jacsum hy hu).mul_right _).tsum_sub (su.mul_left _),tsum_mul_right,tsum_mul_left,
    h.jtp hy hu,eq]

private def Lam (p x z : ℂ) :=
  x^2*z * ∑' k, jac (p^2) (x^2*z) k * (p^2)^k * ker (p^2) (z*p) k

private lemma Disk.compH (h : Disk p) (hx : Disk x) (hy : Disk (p/x))
    (hz : Disk z) (hw : Disk (p/z)) (ha : Disk (x^2*z)) (hc : Disk (p^2/(x^2*z))) :
    (J (p^2)*P (x^2*z) (p^2)*P (p^2/(x^2*z)) (p^2))* (x*tenthH x p) -
      Lam p x z =
      x * (Kr p x z * (J (p^2)*P z (p^2)*P (p^2/z) (p^2))) / thetaPhi (-p) := by
  have hp := h.nz
  have hn : thetaPhi (-p) ≠ 0 := by
    rw [h.phi]
    exact mul_ne_zero (mul_ne_zero h.sq.jnz (h.sq.pnz h)) (h.sq.pnz h)
  have b : Disk (z*p) := ⟨mul_ne_zero hz.nz hp,by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz.lt h.lt.le⟩
  have v : Disk (p^2/(z*p)) := by rw [show p^2/(z*p)=p/z by field_simp]; exact hw
  have u : Disk (p^2/z) := by
    rw [show p^2/z=p/z*p by ring]
    exact ⟨mul_ne_zero hw.nz hp,by
      rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hw.lt h.lt.le⟩
  let f := fun m : ℤ => coeffK p x (p^2) m * z^m
  have st (m : ℤ) : f (m+1) = -(x^2*z)*(p^2)^m*f m - x*z*thetaPhi (-p)*(z*p)^m := by
    unfold f
    rw [h.kstep2 hx hy,zpow_add₀ hz.nz,zpow_one,mul_zpow,show (p^2)^m=(p^m)^2 by
      rw [zp,mul_comm (↑(2:ℕ):ℤ),zpow_mul,zpow_natCast]]
    ring
  have hh : tenthH x p = 1/thetaPhi (-p)*coeffK p x (p^2) 0 := by
    unfold tenthH coeffK
    rw [← (Equiv.neg ℤ).tsum_eq (fun j => E (p^2) j * ker p x (0-j))]
    congr 1
    apply tsum_congr
    intro j
    have he : 0 ≤ j*(j+1) := by nlinarith [trpos (j+1),tr2 (j+1)]
    simp only [Equiv.neg_apply,E,ker,zero_sub,neg_neg,sg_neg,trn,zp]
    rw [← zpow_natCast p (j*(j+1)).toNat,Int.toNat_of_nonneg he,
      show (↑(2:ℕ):ℤ)*tr (j+1)=j*(j+1) by norm_num; linarith [tr2 (j+1)],
      div_eq_mul_inv,mul_comm x,sg]
  have t := h.sq.solve ha hc b v (x*z*thetaPhi (-p)) f st
  rw [hh,← (h.convK hx hy hz hw h.sq u).2,t,show f 0=coeffK p x (p^2) 0 by simp [f],Lam]
  field_simp

-- Bailey pair. The odd sequence B satisfies an inhomogeneous two-step shift.
private def D (q : ℂ) (B : ℤ → ℂ) (n : ℕ) :=
  M q n (fun j => q^(-j)*B j)

private lemma oddM {B : ℤ → ℂ} (ho : ∀ j, B (-j) = -B j) (q : ℂ) (n : ℕ) :
    M q n B = 0 := by
  apply antiSum _ (Equiv.neg ℤ)
  intro j
  simp only [Equiv.neg_apply,kneg,ho,mul_neg]

private lemma Disk.dstep (h : Disk q) {B : ℤ → ℂ} (ho : ∀ j, B (-j) = -B j)
    (hs : ∀ j : ℤ, q^(-j)*B (j+1) - (q^j)^2*B (j-1) = -2*q*E q (-j))
    (n : ℕ) (hn : 0 < n) :
    D q B n = (1-q^(2*n+1))*(1+q^n)*D q B (n+1) := by
  let X := q^(n+1)
  let Z := fun j : ℤ => (q^j)^2*B j
  let Y := fun j : ℤ => q^j*B j
  let W := fun j : ℤ => q^(-j)*B j
  have my : M q (n+1) Y = -M q (n+1) W := by
    rw [← mneg q (n+1) Y]
    simp only [M,Y,W,ho,mul_neg,tsum_neg]
  have mb := oddM ho q (n+1)
  have left : M q n (fun j => q^(-j)*B (j+1)) =
      q*M q (n+1) W - (q+1)*X*M q (n+1) B + X^2*M q (n+1) Y := by
    unfold M
    rw [← shift _ (-1),← tsum_mul_left,← tsum_mul_left,← tsum_mul_left,
      ← ((ks ..).mul_left _).tsum_sub ((ks ..).mul_left _),
      ← (((ks ..).mul_left _).sub ((ks ..).mul_left _)).tsum_add ((ks ..).mul_left _)]
    apply tsum_congr
    intro j
    have u : K q n (j+ -1) = K q (n+1) j * ((1-X*q^j)*(1-q^n*q^j)) := by
      unfold K X
      rw [show (n:ℤ)-(j+ -1)=↑(n+1:ℕ)-j by omega,
        show (n:ℤ)+(j+ -1)=n+j-1 by omega,h.ip,
        show (n:ℤ)+j=↑(n+1:ℕ)+j-1 by omega,h.ip]
      rw [show (↑(n+1:ℕ):ℤ)+j-1=n+j by omega,zpow_add₀ h.nz,zpow_add₀ h.nz,
        zpow_natCast,zpow_natCast]
      ring
    simp only [W,Y,u,show j+ -1+1=j by ring,show -(j+ -1)= -j+1 by ring,
      zpow_add₀ h.nz,zpow_neg,zpow_one,X,pow_succ]
    have := zpow_ne_zero j h.nz
    field_simp
    ring
  have right : M q n (fun j => (q^j)^2*B (j-1)) =
      q^2*M q (n+1) Z - (q^2+q)*X*M q (n+1) Y + q*X^2*M q (n+1) B := by
    unfold M
    rw [← shift _ 1,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left,
      ← ((ks ..).mul_left _).tsum_sub ((ks ..).mul_left _),
      ← (((ks ..).mul_left _).sub ((ks ..).mul_left _)).tsum_add ((ks ..).mul_left _)]
    apply tsum_congr
    intro j
    have u : K q n (j+1) = K q (n+1) j * ((1-X*q^(-j))*(1-q^n*q^(-j))) := by
      unfold K X
      rw [show (n:ℤ)+(j+1)=↑(n+1:ℕ)+j by omega,
        show (n:ℤ)-(j+1)=n-j-1 by omega,h.ip,
        show (n:ℤ)-j=↑(n+1:ℕ)-j-1 by omega,h.ip]
      rw [show (↑(n+1:ℕ):ℤ)-j-1=n-j by omega,sub_eq_add_neg (n:ℤ) j,
        sub_eq_add_neg _ j,zpow_add₀ h.nz,zpow_add₀ h.nz,zpow_natCast,zpow_natCast]
      ring
    simp only [Z,Y,u,add_sub_cancel_right,zpow_add₀ h.nz,zpow_neg,zpow_one,X,pow_succ]
    have := zpow_ne_zero j h.nz
    field_simp
    ring
  have eq : M q n (fun j => q^(-j)*B (j+1)) - M q n (fun j => (q^j)^2*B (j-1)) =
      -2*q*M q n (fun j => E q (-j)) := by
    unfold M
    rw [← (ks ..).tsum_sub (ks ..),← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [← mul_sub,hs]; ring
  rw [left,right,my,mb,mneg,show M q n (E q) = 0 by
    cases n with
    | zero => omega
    | succ m => exact h.em m] at eq
  have prev : M q n Y = (1+X^2)*M q (n+1) Y - X*(M q (n+1) Z + M q (n+1) B) := by
    unfold M
    rw [← (ks ..).tsum_add (ks ..),← tsum_mul_left,← tsum_mul_left,
      ← ((ks ..).mul_left _).tsum_sub (((ks ..).add (ks ..)).mul_left _)]
    apply tsum_congr
    intro j
    simp only [h.kprev n,Y,Z,X,zpow_neg]
    have := zpow_ne_zero j h.nz
    field_simp
    ring
  have my' : M q n Y = -M q n W := by
    rw [← mneg q n Y]
    simp only [M,Y,W,ho,mul_neg,tsum_neg]
  rw [my',my,mb] at prev
  change M q n W = _ * M q (n+1) W
  unfold X at eq prev
  rw [show 2*n+1=n+n+1 by omega,pow_succ,pow_add]
  simp only [pow_succ] at eq prev
  apply mul_left_cancel₀ h.nz
  linear_combination -q * prev - q^n * eq

private def T (n : ℕ) := n*(n+1)/2
private lemma tcast (n : ℕ) : (T n : ℤ) = tr ((n:ℤ)+1) := by
  simp [T,tr,mul_comm]
private lemma ts (n : ℕ) : T (n+1) = T n + (n+1) := by
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add,tcast,Nat.cast_one,trs]
private lemma ta (i j : ℕ) : T (i+j) = T j + (T i+i*j) := by
  induction i with
  | zero => simp [T]
  | succ i ih => rw [Nat.succ_add,ts,ih,ts]; ring
private lemma tle (i : ℕ) : i ≤ T i := by
  cases i with
  | zero => exact le_rfl
  | succ i => rw [ts]; omega
private def wt (q : ℂ) (n : ℕ) := q^(T n)*qPoch (-1) q n
private def col (q : ℂ) (j : ℤ) := ∑' n, wt q n * K q n j

private lemma Disk.ws (h : Disk q) : Summable (wt q) := by
  apply smulLim _ (h.plim (-1))
  apply (summable_geometric_of_lt_one (norm_nonneg q) h.lt).of_norm_bounded
  intro i
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) h.lt.le (tle i)

private lemma Disk.cs (h : Disk q) (j : ℤ) : Summable fun n => wt q n * K q n j := by
  obtain ⟨C,hC,hc⟩ := h.ib
  refine smulB h.ws (B := C*C) fun n => ?_
  rw [K,norm_mul]; gcongr <;> exact hc _

-- A telescoping certificate for the columns of the limiting Bailey transform.
private lemma Disk.colstep (h : Disk q) (j : ℕ) :
    (1+q^(j+1))*col q (↑(j+1:ℕ)) = q^(j+1)*(1+q^j)*col q j := by
  let g := fun n : ℕ => wt q n * K q n j * (1-q^((n:ℤ)-j))
  have gs : Summable g := by
    have hn := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.lt
    simp only [g,zpow_sub₀ h.nz,zpow_natCast]
    exact smulLim (h.cs j) (tendsto_const_nhds.sub (hn.div_const _))
  have eq (n : ℕ) :
      (1+q^(j+1))*(wt q n * K q n (↑(j+1:ℕ))) -
      q^(j+1)*(1+q^j)*(wt q n * K q n j) =
      (1-q*(q^j)^2)*(g n - g (n+1)) := by
    let v := wt q n * Iq q ((n:ℤ)+j+1) * Iq q ((n:ℤ)-j)
    have a : wt q n * K q n (↑(j+1:ℕ)) = v*(1-q^((n:ℤ)-j)) := by
      rw [K,show (n:ℤ)-↑(j+1:ℕ)=n-j-1 by omega,h.ip,
        show (n:ℤ)+↑(j+1:ℕ)=n+j+1 by omega]
      unfold v; ring
    have b : wt q n * K q n j = v*(1-q*q^n*q^j) := by
      have r := h.ip ((n:ℤ)+j+1)
      rw [add_sub_cancel_right,zpow_add₀ h.nz,zpow_add₀ h.nz,zpow_natCast,zpow_natCast,
        zpow_one] at r
      rw [K,r]; unfold v; ring
    have c : g (n+1) = v*(q*q^n*(1+q^n)) := by
      have r : wt q (n+1) = wt q n * (q*q^n*(1+q^n)) := by
        rw [wt,wt,ts,ps,pow_add,pow_succ]; ring
      unfold g
      rw [r,K,mul_assoc _ (Iq .. * _),mul_assoc (Iq ..),mul_comm (Iq q (↑(n+1:ℕ)-j)),← h.ip,
        show (↑(n+1:ℕ):ℤ)-j-1=n-j by omega,show (↑(n+1:ℕ):ℤ)+j=n+j+1 by omega]
      unfold v; ring
    rw [a,b,c,show g n=v*(1-q*q^n*q^j)*(1-q^((n:ℤ)-j)) by unfold g; rw [b],
      zpow_sub₀ h.nz,zpow_natCast,zpow_natCast,pow_succ]
    have := h.nz
    field_simp
    ring
  have gz : g 0 = 0 := by
    cases j with
    | zero => simp [g]
    | succ k => simp [g,K,Iq]
  apply sub_eq_zero.mp
  unfold col
  rw [← tsum_mul_left,← tsum_mul_left,← ((h.cs _).mul_left _).tsum_sub ((h.cs _).mul_left _)]
  simp_rw [eq]
  rw [tsum_mul_left,gs.tsum_sub ((summable_nat_add_iff 1).mpr gs),gs.tsum_eq_zero_add,gz]
  ring

private lemma Disk.column (h : Disk q) (j : ℤ) :
    (1+q^j)*col q j = q^(tr (j+1)) * (P (-1) q * (J q)⁻¹) := by
  let f := fun (d i : ℕ) => q^(T i+i*d)*qPoch (-1) q (i+d)*
    Iq q (↑(i+2*d:ℕ))*Iq q i
  have eq (d : ℕ) : col q d = q^(T d)*∑' i, f d i := by
    unfold col
    rw [← (h.cs d).sum_add_tsum_nat_add d]
    have hz : ∑ i ∈ Finset.range d, wt q i*K q i d = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.mp hi
      simp [K,Iq,show ¬ (d:ℤ) ≤ i by omega]
    rw [hz,zero_add,← tsum_mul_left]
    apply tsum_congr
    intro i
    unfold wt K f
    rw [ta,pow_add,show (↑(i+d:ℕ):ℤ)+d=↑(i+2*d:ℕ) by omega,
      show (↑(i+d:ℕ):ℤ)-d=i by omega]
    ring
  have const (d : ℕ) : (1+q^d)*(∑' i, f d i) = 2*col q 0 := by
    induction d with
    | zero =>
      have r := eq 0
      norm_num [T] at r ⊢
      exact r.symm
    | succ d ih =>
      have t := h.colstep d
      rw [eq,eq,ts,pow_add] at t
      rw [← ih]
      apply mul_left_cancel₀ (pow_ne_zero (T d) h.nz)
      apply mul_left_cancel₀ (pow_ne_zero (d+1) h.nz)
      linear_combination t
  obtain ⟨B,hB,hb⟩ := h.ib
  obtain ⟨C,hC,hc⟩ := boundLim (h.plim (-1))
  have lim : Tendsto (fun d => ∑' i, f d i) atTop
      (𝓝 (∑' i : ℕ, if i=0 then P (-1) q * (J q)⁻¹ else 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (norm_nonneg q) h.lt).mul_right (C*B*B)) (fun i => ?_) ?_
    · have ht : Tendsto (fun d : ℕ => i+2*d) atTop atTop :=
        tendsto_atTop_mono (fun d => by change d ≤ i+2*d; omega) tendsto_id
      have hu := (h.plim (-1)).comp (tendsto_add_atTop_nat i)
      by_cases hi : i = 0
      · subst i
        simpa only [f,show T 0=0 by rfl,zero_mul,zero_add,pow_zero,one_mul,if_true,
          show Iq q (↑(0:ℕ))=1 by simp [Iq,qPoch],mul_one,Function.comp_apply,add_zero]
          using hu.mul (h.ilim.comp ht)
      have ht' : Tendsto (fun d : ℕ => T i+i*d) atTop atTop :=
        tendsto_atTop_mono (fun d => by
          change d ≤ T i + i*d
          exact (Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hi)).trans (Nat.le_add_left ..)) tendsto_id
      have hl := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.lt).comp ht'
      simpa only [hi,if_false,zero_mul,Function.comp_apply,f,add_comm i] using
        (((hl.mul hu).mul (h.ilim.comp ht)).mul_const (Iq q i))
    exact Eventually.of_forall fun d i => by
      simp only [f,norm_mul,norm_pow]
      rw [← mul_assoc _ (C*B),← mul_assoc _ C]
      gcongr 3 <;> first | exact hb _ | exact hc _ |
        exact pow_le_pow_of_le_one (norm_nonneg _) h.lt.le ((tle i).trans (Nat.le_add_right ..))
  have ht := (tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.lt)
    (a := (1:ℂ))).mul lim
  simp_rw [const] at ht
  have val : 2*col q 0 = P (-1) q * (J q)⁻¹ := by
    simpa using tendsto_nhds_unique tendsto_const_nhds ht
  have nat (d : ℕ) : (1+q^(d:ℤ))*col q d = q^(tr ((d:ℤ)+1))*(P (-1) q*(J q)⁻¹) := by
    rw [eq,← tcast,zpow_natCast,zpow_natCast,← val,← const]
    ring
  rcases le_or_gt 0 j with hj|hj
  · simpa only [Int.toNat_of_nonneg hj] using nat j.toNat
  have t := nat (-j).toNat
  rw [Int.toNat_of_nonneg (by omega),show tr (-j+1) = tr j by linarith [tr2 (-j+1),tr2 j],
    show col q (-j)=col q j by simp [col,kneg],zpow_neg] at t
  rw [trs,zpow_add₀ h.nz]
  have := zpow_ne_zero j h.nz
  field_simp at t
  linear_combination t

private lemma Disk.pminus (h : Disk q) :
    P (-1) q * (J q)⁻¹ * thetaPhi (-q) = 2 := by
  have a : P (-1) q = 2 * P (-q) q := by
    have eq (n : ℕ) : qPoch (-1) q (n+1) = 2*qPoch (-q) q n := by
      induction n with
      | zero => norm_num [qPoch]
      | succ n ih => rw [ps,ps (-q),ih,pow_succ]; ring
    have t := (h.plim (-1)).comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def,eq] at t
    exact tendsto_nhds_unique t ((h.plim (-q)).const_mul 2)
  have b : J q * P (-q) q = J (q^2) := by
    unfold J P qPochInf
    rw [← (h.pm q).tprod_mul (h.pm (-q))]
    apply tprod_congr
    intro n
    rw [show (q^2)^n=(q^n)^2 by ring]
    ring
  have c : J q = P q (q^2) * J (q^2) := by
    exact (h.split q).trans (by rw [← pow_two]; rfl)
  have hn := h.jnz
  rw [h.phi,a]
  field_simp
  linear_combination P q (q^2) * b - (P (-q) q * P q (q^2) + 1) * c

private lemma Disk.pairTerm (h : Disk q) {B : ℤ → ℂ} (ho : ∀ j, B (-j) = -B j)
    (hb : B 1 = -q)
    (hs : ∀ j : ℤ, q^(-j)*B (j+1) - (q^j)^2*B (j-1) = -2*q*E q (-j))
    (m : ℕ) :
    wt q (m+1) * M q (m+1) (fun j => (1+q^j)*B j) =
      2*(q^(T (m+1))/qPoch q (q^2) (m+1)) := by
  have h0 : B 0 = 0 := by have t := ho 0; rw [neg_zero] at t; linear_combination t/2
  have d1 : D q B 1 = -(1-q)⁻¹ := by
    let f := fun j : ℤ => K q 1 j * (q^(-j)*B j)
    have eq : D q B 1 = ∑ j ∈ ({-1,0,1} : Finset ℤ), f j := by
      apply tsum_eq_sum
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases lt_or_ge j (-1) with hj'|hj'
      · simp [K,Iq,show ¬ (0:ℤ) ≤ 1+j by omega]
      simp [K,Iq,show ¬ j ≤ 1 by omega]
    have hp := h.nz
    have hn := h.ne
    have hs' := h.sq.ne
    rw [eq]
    norm_num [f,K,Iq,qPoch,show (2:ℤ).toNat=2 by rfl,Finset.prod_range_succ,ho,h0,hb,← pow_two]
    field_simp
    ring
  have norm (n : ℕ) : -D q B (n+1)*qPoch (-1) q (n+1)*qPoch q (q^2) (n+1) = 2 := by
    induction n with
    | zero =>
      rw [d1]
      have := h.ne
      simp [qPoch]
      field_simp
      ring
    | succ n ih =>
      rw [h.dstep ho hs (n+1) (by omega)] at ih
      rw [ps,ps q,show q*(q^2)^(n+1)=q^(2*(n+1)+1) by rw [pow_succ' q (2*(n+1)),pow_mul]]
      linear_combination ih
  have eq : M q (m+1) (fun j => (1+q^j)*B j) = -D q B (m+1) := by
    have t := oddM ho q (m+1)
    unfold D
    rw [← mneg q _ (fun j => q^(-j)*B j)]
    conv_rhs => rw [← zero_add (-_),← t]
    unfold M
    rw [← sub_eq_add_neg,← (ks ..).tsum_sub (ks ..)]
    apply tsum_congr
    intro j
    rw [ho,neg_neg]; ring
  have hn : qPoch q (q^2) (m+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h.sq.fac h i
  rw [wt,eq]
  field_simp
  linear_combination q^(T (m+1)) * norm m

private lemma Disk.bailey (h : Disk q) {B : ℤ → ℂ} (ho : ∀ j, B (-j) = -B j)
    (hb : B 1 = -q)
    (hs : ∀ j : ℤ, q^(-j)*B (j+1) - (q^j)^2*B (j-1) = -2*q*E q (-j))
    (ha : Summable (fun j => (1+q^j)*B j)) :
    thetaPhi (-q) * mockPsi10 q = ∑' j, q^(tr (j+1))*B j := by
  let a := fun j => (1+q^j)*B j
  let f := fun (j : ℤ) (n : ℕ) => wt q n * (K q n j * a j)
  obtain ⟨C,hC,hc⟩ := h.ib
  have hf : Summable (Function.uncurry f) := by
    apply ((ha.norm.mul_of_nonneg h.ws.norm (fun i => norm_nonneg _) (fun i => norm_nonneg _)).mul_right
      (C*C)).of_norm_bounded
    rintro ⟨j,n⟩
    change ‖wt q n * (K q n j * a j)‖ ≤ ‖a j‖ * ‖wt q n‖ * (C*C)
    simp only [norm_mul,K]
    rw [mul_comm _ ‖a j‖,← mul_assoc,mul_comm ‖wt q n‖]
    gcongr <;> apply hc
  have row (j) : ∑' n, f j n = (P (-1) q * (J q)⁻¹) * (q^(tr (j+1))*B j) := by
    unfold f a
    simp_rw [← mul_assoc (wt q _) (K q _ j)]
    rw [tsum_mul_right,← col,← mul_assoc, mul_comm (col q j),h.column]
    ring
  have th : Summable (fun n => wt q n * M q n a) := by
    have t := (hf.comp_injective (Equiv.prodComm ℕ ℤ).injective).prod
    change Summable (fun n => ∑' j, wt q n * (K q n j * a j)) at t
    simp_rw [tsum_mul_left] at t
    exact t
  have e : ∑' n, wt q n * M q n a = (P (-1) q * (J q)⁻¹) * ∑' j, q^(tr (j+1))*B j := by
    unfold M
    simp_rw [← tsum_mul_left (a := wt q _)]
    change (∑' n, ∑' j, f j n) = _
    rw [hf.tsum_comm]
    simp_rw [row]
    rw [tsum_mul_left]
  have h0 : B 0 = 0 := by have t := ho 0; rw [neg_zero] at t; linear_combination t/2
  rw [th.tsum_eq_zero_add,m0,show a 0=0 by simp [a,h0],mul_zero,zero_add] at e
  unfold a at e
  simp_rw [h.pairTerm ho hb hs,tsum_mul_left] at e
  change 2 * mockPsi10 q = _ at e
  linear_combination thetaPhi (-q) / 2 * e + (∑' j, q^(tr (j+1))*B j) / 2 * h.pminus

-- A bounded partial theta kernel. Reflection supplies the negative half
-- without estimating any large canceling terms there.
private def tailF (q : ℂ) (t : ℤ) (n : ℕ) :=
  sg n * q^((n:ℤ)^2+(2*t-1)*n)
private def F (q : ℂ) (t : ℤ) :=
  if 0 < t then ∑' n, tailF q t n else 1 - ∑' n, tailF q (1-t) n
private lemma flipF (q : ℂ) (t : ℤ) : F q (1-t) = 1-F q t := by
  by_cases ht : 0 < t
  · simp only [F,if_pos ht,if_neg (show ¬ 0 < 1-t by omega),sub_sub_cancel]
  simp only [F,if_neg ht,if_pos (show 0 < 1-t by omega),sub_sub_cancel]

private lemma Disk.tf (h : Disk q) {t : ℤ} (ht : 0 < t) (n : ℕ) :
    ‖tailF q t n‖ ≤ ‖q‖^n := by
  rw [tailF,norm_mul,sg_n,one_mul,norm_zpow,← zpow_natCast]
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  nlinarith [show (0:ℤ) ≤ n by omega]
private lemma Disk.fb (h : Disk q) : ∃ C : ℝ, ∀ t, ‖F q t‖ ≤ C := by
  have hs := summable_geometric_of_lt_one (norm_nonneg q) h.lt
  have u (t : ℤ) (ht : 0 < t) : ‖∑' n, tailF q t n‖ ≤ ∑' n : ℕ, ‖q‖^n :=
    (norm_tsum_le_tsum_norm (hs.of_norm_bounded (h.tf ht)).norm).trans
      ((hs.of_norm_bounded (h.tf ht)).norm.tsum_le_tsum (h.tf ht) hs)
  refine ⟨1+∑' n : ℕ, ‖q‖^n, fun t => ?_⟩
  unfold F
  split_ifs with ht
  · exact (u t ht).trans (le_add_of_nonneg_left zero_le_one)
  exact (norm_sub_le ..).trans (add_le_add (le_of_eq norm_one) (u _ (by omega)))
private lemma Disk.fs (h : Disk q) (t : ℤ) :
    F q t = 1-q^(2*t)*F q (t+1) := by
  have pos (i : ℤ) (hi : 0 < i) : F q i = 1-q^(2*i)*F q (i+1) := by
    have hs := (summable_geometric_of_lt_one (norm_nonneg q) h.lt).of_norm_bounded (h.tf hi)
    simp only [F,if_pos hi,if_pos (show 0 < i+1 by omega)]
    rw [hs.tsum_eq_zero_add,show tailF q i 0=1 by simp [tailF,sg],sub_eq_add_neg,
      ← tsum_mul_left,← tsum_neg]
    congr 1
    apply tsum_congr
    intro n
    simp only [tailF,Nat.cast_add,Nat.cast_one,sg_s,neg_mul,neg_inj]
    rw [mul_left_comm,← zpow_add₀ h.nz]; ring_nf
  rcases lt_trichotomy t 0 with ht|ht|ht
  · have a := flipF q (t+1)
    rw [show 1-(t+1)= -t by ring,pos (-t) (by omega),show -t+1=1-t by ring,flipF,
      show 2*(-t)= -(2*t) by ring,zpow_neg] at a
    have := zpow_ne_zero (2*t) h.nz
    field_simp at a
    linear_combination a
  · subst t
    simpa using flipF q 1
  exact pos t ht

private def w (q : ℂ) (d k : ℤ) := sg k * q^(5*k^2+(2*d+1)*k)
private def V (q : ℂ) (d n : ℤ) := ∑' k, w q d k * F q (n+5*k+d)
private def W (q : ℂ) := ∑' k, w q 0 k
private def U (q : ℂ) (n : ℤ) := (V q 0 n + V q (-1) n) / W q

private lemma Disk.wsum (h : Disk q) (d : ℤ) : Summable (w q d) := by
  apply (h.gauss 5 (2*d+1) 0 (by decide)).of_norm_bounded
  intro k
  simp [w,sg_n,norm_zpow]
private lemma wneg (q : ℂ) (k : ℤ) : w q 0 (-k) = w q (-1) k := by
  rw [w,w,sg_neg]; ring_nf
private lemma wm (q : ℂ) : ∑' k, w q (-1) k = W q := by
  simp_rw [← wneg]
  exact (Equiv.neg ℤ).tsum_eq (w q 0)
private lemma Disk.vs (h : Disk q) (d n : ℤ) :
    Summable fun k => w q d k * F q (n+5*k+d) := by
  obtain ⟨_,hb⟩ := h.fb
  exact smulB (h.wsum d) fun _ => hb _
private lemma Disk.vstep (h : Disk q) (d n : ℤ) :
    V q d n = (∑' k, w q d k) + q^(2*n-6)*V q d (n-4) := by
  unfold V
  conv_rhs => rhs; rhs; rw [← shift _ 1]
  have t := (h.vs d (n-4)).comp_injective (i := fun k => k+1) (by simp [Function.Injective])
  simp only [Function.comp_def] at t
  rw [← tsum_mul_left,← (h.wsum d).tsum_add (t.mul_left _)]
  apply tsum_congr
  intro k
  rw [h.fs (n+5*k+d),show n-4+5*(k+1)+d=n+5*k+d+1 by ring]
  have e : q^(2*n-6)*w q d (k+1) = -(w q d k * q^(2*(n+5*k+d))) := by
    rw [w,w,sg_s,neg_mul,mul_neg,neg_inj,mul_left_comm,← zpow_add₀ h.nz,
      mul_assoc,← zpow_add₀ h.nz]
    ring_nf
  rw [← mul_assoc _ (w ..) _,e]
  ring
private lemma Disk.vflip (h : Disk q) (n : ℤ) :
    V q (-1) (2-n) = W q - V q 0 n := by
  unfold V W
  rw [← (h.wsum 0).tsum_sub (h.vs 0 n)]
  rw [← (Equiv.neg ℤ).tsum_eq (fun k => w q (-1) k * F q (2-n+5*k+ -1))]
  apply tsum_congr
  intro k
  rw [Equiv.neg_apply,← wneg,neg_neg,show 2-n+5*(-k)+ -1=1-(n+5*k+0) by ring,flipF]
  ring

private def A (q : ℂ) (n : ℤ) := U q n + q^(n-2)*U q (n-2)
private def Bq (q : ℂ) (n : ℤ) := E q (-n)*A q n

private lemma Disk.ustep (h : Disk q) (hw : W q ≠ 0) (n : ℤ) :
    U q n = 2+q^(2*n-6)*U q (n-4) := by
  unfold U
  rw [h.vstep 0 n,h.vstep (-1) n,wm]
  change (W q + _ + (W q + _)) / W q = _
  field_simp
  ring
private lemma Disk.uflip (h : Disk q) (hw : W q ≠ 0) (n : ℤ) :
    U q (2-n) = 2-U q n := by
  have e := h.vflip (2-n)
  rw [sub_sub_cancel] at e
  unfold U
  rw [h.vflip,e]
  field_simp
  ring
private lemma Disk.astep (h : Disk q) (hw : W q ≠ 0) (n : ℤ) :
    A q (n+2) = 2 + q^n*A q n := by
  rw [A,A,h.ustep hw (n+2),add_sub_cancel_right,show n+2-4=n-2 by ring,
    show 2*(n+2)-6=n+(n-2) by ring,zpow_add₀ h.nz]
  ring
private lemma Disk.aflip (h : Disk q) (hw : W q ≠ 0) (n : ℤ) :
    A q (-n) = -q^n*A q n := by
  have u := h.ustep hw (n+2)
  rw [show n+2-4=n-2 by ring,show 2*(n+2)-6=n+(n-2) by ring,zpow_add₀ h.nz] at u
  have v := h.ustep hw (2-n)
  rw [h.uflip hw,show 2-n-4= -n-2 by ring,show 2*(2-n)-6= -n+(-n-2) by ring,
    zpow_add₀ h.nz,zpow_neg] at v
  have t : U q (-n) = 2-U q (n+2) := by simpa using h.uflip hw (n+2)
  have hn := zpow_ne_zero n h.nz
  field_simp at v
  rw [A,A,t,u]
  linear_combination -v
private lemma Disk.bodd (h : Disk q) (hw : W q ≠ 0) (j : ℤ) :
    Bq q (-j) = -Bq q j := by
  rw [Bq,Bq,h.aflip hw,neg_neg,h.en]; ring
private lemma Disk.bone (h : Disk q) (hw : W q ≠ 0) : Bq q 1 = -q := by
  have t := h.astep hw (-1)
  rw [show (-1:ℤ)+2=1 by decide,h.aflip hw,zpow_neg_one,zpow_one] at t
  have hn := h.nz
  field_simp at t
  have e : A q 1 = 1 := by linear_combination t/2
  norm_num [Bq,e,E,sg,tr]
private lemma Disk.bs (h : Disk q) (hw : W q ≠ 0) (j : ℤ) :
    q^(-j)*Bq q (j+1) - (q^j)^2*Bq q (j-1) = -2*q*E q (-j) := by
  have e : E q (-(j+1)) = -q^(j+1)*E q (-j) := by rw [h.en,h.es,h.en]; ring
  have u : E q (-(j-1)) = -(q^j)⁻¹ * E q (-j) := by
    rw [show -(j-1)= -j+1 by ring,h.es,zpow_neg]
  have t := h.astep hw (j-1)
  rw [show j-1+2=j+1 by ring,zpow_sub₀ h.nz,zpow_one] at t
  rw [Bq,Bq,e,u,t,zpow_add₀ h.nz,zpow_one,zpow_neg]
  have := h.nz
  have := zpow_ne_zero j h.nz
  field_simp
  ring

private lemma Disk.ub (h : Disk q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖U q n‖ ≤ C := by
  obtain ⟨C,hc⟩ := h.fb
  let b := fun d => ∑' k, ‖w q d k‖ * C
  have bv (d n : ℤ) : ‖V q d n‖ ≤ b d := by
    refine (norm_tsum_le_tsum_norm (h.vs d n).norm).trans
      ((h.vs d n).norm.tsum_le_tsum ?_ ((h.wsum d).norm.mul_right C))
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)
  have u (n : ℤ) : ‖U q n‖ ≤ (b 0+b (-1))/‖W q‖ := by
    rw [U,norm_div]
    exact div_le_div_of_nonneg_right ((norm_add_le ..).trans (add_le_add (bv ..) (bv ..)))
      (norm_nonneg _)
  exact ⟨_,(norm_nonneg _).trans (u 0),u⟩

private lemma Disk.bsum (h : Disk q) (hw : W q ≠ 0) :
    Summable (fun j => (1+q^j)*Bq q j) := by
  obtain ⟨C,hc,hb⟩ := h.ub
  have pos (n : ℤ) (hn : 0 ≤ n) : ‖A q n‖ ≤ C + ‖q‖^(-2:ℤ)*C := by
    rw [A]
    refine (norm_add_le ..).trans (add_le_add (hb _) ?_)
    rw [norm_mul,norm_zpow]
    exact mul_le_mul (zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le (by omega)) (hb _)
      (norm_nonneg _) (by positivity)
  have ab (n : ℤ) : ‖A q n‖ ≤ C + ‖q‖^(-2:ℤ)*C := by
    rcases le_or_gt 0 n with hn|hn
    · exact pos n hn
    have ht := h.aflip hw (-n)
    rw [neg_neg] at ht
    rw [ht,norm_mul,norm_neg,norm_zpow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le (show 0 ≤ -n by omega))).trans
      (pos _ (by omega))
  have su : Summable fun j => (1+q^j)*E q (-j) := by
    have t := h.esum.comp_injective (Equiv.neg ℤ).injective
    have r := h.esum.comp_injective (i := fun j : ℤ => -(j+1)) (by simp [Function.Injective])
    refine (t.sub (r.mul_left q⁻¹)).congr fun j => ?_
    simp only [Function.comp_apply,Equiv.neg_apply,h.en,h.es,zpow_add₀ h.nz,zpow_one]
    have := h.nz
    field_simp
    ring
  simpa only [Bq,mul_assoc] using smulB su ab

-- Gaussian moments of the partial theta kernel yield geometric denominators.
private def G (q : ℂ) (b n : ℤ) := sg n*q^(n^2+b*n)
private lemma Disk.gs (h : Disk q) (b : ℤ) : Summable (G q b) := by
  apply (h.gauss 1 b 0 (by decide)).of_norm_bounded
  intro n
  simp [G,sg_n,norm_zpow]
private lemma Disk.dz (h : Disk q) {i : ℤ} (hi : i ≠ 0) : 1-q^i ≠ 0 := by
  intro t
  apply hi
  apply (zpow_eq_one_iff_right₀ (norm_nonneg q) h.lt.ne).mp
  rw [← norm_zpow,← sub_eq_zero.mp t,norm_one]
private lemma Disk.moment (h : Disk q) (b t : ℤ) (ht : 2*t-b-1 ≠ 0) :
    ∑' n, G q b n * F q (n+t) = (∑' n, G q b n) / (1-q^(2*t-b-1)) := by
  let f := fun n => G q b n * F q (n+t)
  obtain ⟨_,hb⟩ := h.fb
  have hs : Summable f := smulB (h.gs b) fun _ => hb _
  have s := hs.comp_injective (i := fun n : ℤ => n+1) (by simp [Function.Injective])
  simp only [Function.comp_def] at s
  apply (eq_div_iff (h.dz ht)).mpr
  change (∑' n, f n) * _ = _
  rw [mul_sub,mul_one]
  conv_lhs => rhs; lhs; rw [← shift f 1]
  rw [← tsum_mul_right,← hs.tsum_sub (s.mul_right _)]
  apply tsum_congr
  intro n
  have u : G q b (n+1)*q^(2*t-b-1) = -(G q b n*q^(2*(n+t))) := by
    rw [G,G,sg_s,neg_mul,neg_mul,neg_inj,mul_assoc,mul_assoc,← zpow_add₀ h.nz,
      ← zpow_add₀ h.nz]
    ring_nf
  unfold f
  rw [h.fs (n+t),show n+1+t=n+t+1 by ring,mul_right_comm (G q b (n+1)),u]
  ring

private lemma Disk.gv (h : Disk q) (b d : ℤ) (hd : ∀ k : ℤ, 2*(5*k+d)-b-1 ≠ 0) :
    ∑' n, G q b n * V q d n =
      ∑' k, w q d k * ((∑' n, G q b n) / (1-q^(2*(5*k+d)-b-1))) := by
  let f := fun k n => w q d k * (G q b n * F q (n+(5*k+d)))
  obtain ⟨C,hb⟩ := h.fb
  have hf : Summable (Function.uncurry f) := by
    have t := smulB (summable_mul_of_summable_norm (h.wsum d).norm (h.gs b).norm)
      (g := fun v : ℤ × ℤ => F q (v.2+(5*v.1+d))) (fun _ => hb _)
    exact t.congr fun v => mul_assoc _ _ _
  have r (n : ℤ) : G q b n * V q d n = ∑' k, f k n := by
    rw [V,← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold f
    rw [add_assoc,mul_left_comm]
  simp_rw [r]
  rw [hf.tsum_comm]
  apply tsum_congr
  intro k
  unfold f
  rw [tsum_mul_left,h.moment _ _ (hd k)]

private lemma g1 (q : ℂ) : ∑' n, G q 1 n = 0 := by
  apply antiSum _ (Equiv.subLeft (-1:ℤ))
  intro j
  change G q 1 (-1-j) = _
  rw [G,G,show -1-j= -(j+1) by ring,sg_neg,sg_s,neg_mul]; ring_nf
private lemma Disk.g6 (h : Disk q) :
    ∑' n, G q 6 n = -q^(-9:ℤ)*thetaPhi (-q) := by
  rw [← shift _ (-3),thetaPhi,← tsum_mul_left]
  apply tsum_congr
  intro n
  have e : (-q)^(n.natAbs^2)=sg n*q^(n^2) := by
    rw [← h.ep,E,zp,mul_assoc,← zpow_add₀ h.nz,
      show (↑(2:ℕ):ℤ)*tr n+n=n^2 by norm_num; linarith [tr2 n]]
  rw [G,e,sg_add,show sg (-3)= -1 by norm_num [sg],neg_mul,mul_left_comm (q^(-9:ℤ)),
    ← zpow_add₀ h.nz]
  ring_nf

private lemma Disk.vzero (h : Disk q) (d : ℤ) (hd : d = 0 ∨ d = -1) :
    ∑' n, G q 1 n * V q d n = 0 := by
  rw [h.gv 1 d (by intro k; omega)]
  simp [g1]

private lemma Disk.vlam (h : Disk q) (d : ℤ) (r : ℕ) (hr : (r:ℤ) = 2-2*d) :
    q^6*(∑' n, G q 6 n * V q d n) = thetaPhi (-q) * Lam (q^5) q (q^r) := by
  rw [h.gv 6 d (by intro k; omega),h.g6,← (Equiv.neg ℤ).tsum_eq
    (fun k => w q d k * (-q^(-9:ℤ)*thetaPhi (-q)/(1-q^(2*(5*k+d)-6-1)))),
    Lam,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro k
  let l : ℤ := 10*k+r+5
  have e : jac ((q^5)^2) (q^2*q^r) k = w q d (-k) := by
    rw [jac,E,w,sg_neg,show (q^5)^2=q^10 by ring,← pow_add,zp,zp,mul_assoc,← zpow_add₀ h.nz]
    congr 2
    push_cast
    rw [hr]
    linarith [tr2 k]
  have a : (q^r*q^5)*((q^5)^2)^k=q^l := by
    rw [show (q^5)^2=q^10 by ring,zp,← pow_add,← zpow_natCast q (r+5),← zpow_add₀ h.nz]
    dsimp [l]; push_cast; ring_nf
  have b : q^2*q^r*((q^5)^2)^k=q^l/q^3 := by rw [← a]; have := h.nz; field_simp
  rw [Equiv.neg_apply,e,ker,a,show 2*(5*(-k)+d)-6-1= -l by dsimp [l]; omega,zpow_neg q l,
    zpow_neg q 9,show q^(9:ℤ)=q^9 by norm_num]
  have u := zpow_ne_zero l h.nz
  have hp := h.nz
  rw [show 1-(q^l)⁻¹= -(1-q^l)/q^l by field_simp; ring]
  rw [div_eq_mul_inv,inv_div,div_eq_mul_inv,inv_neg,
    show q^2*q^r*(w q d (-k)*((q^5)^2)^k*(1-q^l)⁻¹) =
      (q^l/q^3)*w q d (-k)*(1-q^l)⁻¹ by rw [← b]; ring]
  field_simp

private lemma Disk.phinz (h : Disk q) : thetaPhi (-q) ≠ 0 := by
  rw [h.phi]
  exact mul_ne_zero (mul_ne_zero h.sq.jnz (h.sq.pnz h)) (h.sq.pnz h)

private lemma Disk.psiLam (h : Disk q) (hw : W q ≠ 0) :
    W q * mockPsi10 q = Lam (q^5) q (q^2) + Lam (q^5) q (q^4) := by
  obtain ⟨C,_,hc⟩ := h.ub
  have su (b : ℤ) := smulB (h.gs b) hc
  have pair (n : ℤ) :
      q^(tr (n+1))*Bq q n = G q 1 n*U q n + q^6*(G q 6 (n+ -2)*U q (n+ -2)) := by
    have eq : q^(tr (n+1))*E q (-n) = G q 1 n := by
      rw [E,sg_neg,trn,mul_left_comm,← zpow_add₀ h.nz,G,
        show tr (n+1)+tr (n+1)=n^2+1*n by linarith [tr2 (n+1)]]
    have e : G q 1 n * q^(n-2) = q^6*G q 6 (n+ -2) := by
      rw [G,G,sg_add,show sg (-2)=1 by norm_num [sg],mul_one,
        ← zpow_natCast q 6,mul_left_comm (q^(↑(6:ℕ):ℤ)),mul_assoc (sg n) (q^(n^2+1*n)),
        ← zpow_add₀ h.nz,← zpow_add₀ h.nz]
      push_cast; ring_nf
    rw [Bq,← mul_assoc,eq,A,mul_add,← mul_assoc _ (q^(n-2)),e,sub_eq_add_neg]
    ring
  have main := h.bailey (h.bodd hw) (h.bone hw) (h.bs hw) (h.bsum hw)
  have sh := ((su 6).mul_left (q^6)).comp_injective (i := fun j : ℤ => j+ -2)
    (by simp [Function.Injective])
  simp only [Function.comp_def] at sh
  simp_rw [pair] at main
  rw [(su 1).tsum_add sh,shift (fun n => q^6*(G q 6 n*U q n)) (-2),tsum_mul_left] at main
  have eval (b : ℤ) :
      W q * (∑' n, G q b n*U q n) =
        (∑' n, G q b n*V q 0 n) + ∑' n, G q b n*V q (-1) n := by
    obtain ⟨L,hb⟩ := h.fb
    have sv (d : ℤ) : Summable fun n => G q b n*V q d n := by
      refine smulB (h.gs b) (B := ∑' k, ‖w q d k‖*L) fun n => ?_
      refine (norm_tsum_le_tsum_norm (h.vs d n).norm).trans
        ((h.vs d n).norm.tsum_le_tsum ?_ ((h.wsum d).norm.mul_right L))
      intro k
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    rw [← (sv 0).tsum_add (sv (-1)),← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [U]; field_simp
  apply mul_left_cancel₀ h.phinz
  rw [mul_left_comm,main,mul_add,eval,h.vzero 0 (Or.inl rfl),h.vzero (-1) (Or.inr rfl),
    zero_add,zero_add,mul_left_comm,eval,mul_add,h.vlam 0 2 (by decide),
    h.vlam (-1) 4 (by decide),mul_add]

private lemma Disk.wprod (h : Disk q) :
    W q = J (q^10) * P (q^4) (q^10) * P (q^6) (q^10) := by
  have e : q^10/q^4=q^6 := by have := h.nz; field_simp
  have hv : Disk (q^10/q^4) := e.symm ▸ h.pow (by decide : 0 < 6)
  have t := (h.pow (by decide : 0 < 10)).jtp (h.pow (by decide : 0 < 4)) hv
  rw [e] at t
  rw [← t,← wm]
  apply tsum_congr
  intro k
  rw [w,jac,E,zp,zp,mul_assoc,← zpow_add₀ h.nz]
  congr 2
  push_cast
  linarith [tr2 k]

private lemma Disk.krValues (h : Disk q) :
    Kr (q^5) q (q^4) = 0 ∧
    Kr (q^5) q (q^2) * ramanujanTheta (-q) (-(q^4)) =
      J (q^5) * J (q^10) * thetaPhi (-(q^5)) := by
  have hp := h.nz
  have h3 := h.pow (by decide : 0 < 3)
  have h4 := h.pow (by decide : 0 < 4)
  have h5 := h.pow (by decide : 0 < 5)
  have t1 : q^5/q = q^4 := by field_simp
  have t2 : q^5/q^2 = q^3 := by field_simp
  have t3 : q^5/q^3 = q^2 := by field_simp
  have t4 : q^5/q^4 = q := by field_simp
  have hx : Disk (q^5/q) := t1.symm ▸ h4
  constructor
  · have r := h5.kronecker h hx h4 (by rw [t4]; exact h)
    have zero : ∑' j, jac (q^5) (q^5) j = 0 := by
      simp only [jac,mul_comm (E _ _),← h5.en]
      exact ((Equiv.neg ℤ).tsum_eq (E (q^5))).trans h5.ezero
    rw [show q*q^4=q^5 by ring,zero,mul_zero,t1,t4] at r
    have a := h5.pnz h
    have b := h5.pnz h4
    exact (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (mul_ne_zero a b))).resolve_right
      (mul_ne_zero (mul_ne_zero h5.jnz b) a)
  have r := h5.kronecker h hx h.sq (by rw [t2]; exact h3)
  rw [show q*q^2=q^3 by ring,h5.jtp h3 (by rw [t3]; exact h.sq),t1,t2,t3] at r
  have e : Kr (q^5) q (q^2) * (P q (q^5) * P (q^4) (q^5)) = J (q^5)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h5.jnz (h5.pnz h.sq)) (h5.pnz h3))
    linear_combination r
  have j : J (q^5) = P (q^5) (q^10) * J (q^10) := by
    have t := h5.split (q^5)
    rw [show (q^5)^2=q^10 by ring,show q^5*q^5=q^10 by ring] at t
    exact t
  rw [h5.theta h h4 (by ring),h5.phi,show (q^5)^2=q^10 by ring]
  calc
    _ = J (q^5) * J (q^5)^2 := by linear_combination J (q^5) * e
    _ = _ := by rw [j]; ring

private lemma Disk.lamValues (h : Disk q) :
    Lam (q^5) q (q^2) + Lam (q^5) q (q^4) =
      W q * (tenthA1 q + 2*q*tenthH q (q^5)) := by
  have hp := h.nz
  have h3 := h.pow (by decide : 0 < 3)
  have h4 := h.pow (by decide : 0 < 4)
  have h5 := h.pow (by decide : 0 < 5)
  have h6 := h.pow (by decide : 0 < 6)
  have h8 := h.pow (by decide : 0 < 8)
  have h10 := h.pow (by decide : 0 < 10)
  have hx : Disk (q^5/q) := by rw [show q^5/q=q^4 by field_simp]; exact h4
  have a := h5.compH h hx h.sq (by rw [show q^5/q^2=q^3 by field_simp]; exact h3)
    (by rw [show q^2*q^2=q^4 by ring]; exact h4)
    (by rw [show (q^5)^2/(q^2*q^2)=q^6 by field_simp]; exact h6)
  have b := h5.compH h hx h4 (by rw [show q^5/q^4=q by field_simp]; exact h)
    (by rw [show q^2*q^4=q^6 by ring]; exact h6)
    (by rw [show (q^5)^2/(q^2*q^4)=q^4 by field_simp]; exact h4)
  obtain ⟨e4,e2⟩ := h.krValues
  rw [show (q^5)^2=q^10 by ring,show q^2*q^2=q^4 by ring,show q^10/q^4=q^6 by field_simp,
    show q^10/q^2=q^8 by field_simp,← h.wprod,← h10.theta h.sq h8 (by ring)] at a
  rw [show (q^5)^2=q^10 by ring,show q^2*q^4=q^6 by ring,show q^10/q^6=q^4 by field_simp,
    mul_right_comm (J (q^10)) (P (q^6) _),← h.wprod,e4,zero_mul,mul_zero,zero_div] at b
  have hw : W q ≠ 0 := by
    rw [h.wprod]
    exact mul_ne_zero (mul_ne_zero h10.jnz (h10.pnz h4)) (h10.pnz h6)
  have ht : ramanujanTheta (-q) (-(q^4)) ≠ 0 := by
    rw [h5.theta h h4 (by ring)]
    exact mul_ne_zero (mul_ne_zero h5.jnz (h5.pnz h)) (h5.pnz h4)
  have corr : W q * tenthA1 q =
      -(q*(Kr (q^5) q (q^2) * ramanujanTheta (-(q^2)) (-(q^8))) / thetaPhi (-(q^5))) := by
    rw [tenthA1,h10.theta h4 h6 (by ring),← h.wprod]
    have hn := h5.phinz
    change W q * (-(q * J (q^5) * J (q^10) * _) / _) = _
    field_simp
    linear_combination ramanujanTheta (-(q^2)) (-(q^8)) * e2
  rw [mul_add (W q),corr]
  linear_combination -a-b

theorem solution(q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    mockPsi10 q = tenthA1 q + 2 * q * tenthH q (q ^ 5) := by
  have h : Disk q := ⟨hq0,hq⟩
  have hw : W q ≠ 0 := by
    rw [h.wprod]
    have t := h.pow (by decide : 0 < 10)
    exact mul_ne_zero (mul_ne_zero t.jnz (t.pnz (h.pow (by decide)))) (t.pnz (h.pow (by decide)))
  exact mul_left_cancel₀ hw ((h.psiLam hw).trans h.lamValues)
