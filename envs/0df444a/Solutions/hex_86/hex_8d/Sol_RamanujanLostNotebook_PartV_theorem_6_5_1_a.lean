-- Prove2me | solution 1 for RamanujanLostNotebook.PartV.theorem_6_5_1_a
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T06:35:08.285091+00:00
-- url     : https://prove2.me/submissions/6677d400-6b15-4fa8-aa5e-29f2ab610521

import Mathlib
import Definitions.hex_6e.hex_80.Def_RamanujanLostNotebook_PartV_shared_mockF0
import Definitions.hex_f4.hex_8b.Def_RamanujanLostNotebook_PartV_shared_mtcPhi
import Definitions.hex_d0.hex_4a.Def_RamanujanLostNotebook_PartV_shared_rrG
import Definitions.hex_10.hex_3c.Def_RamanujanLostNotebook_PartV_shared_thetaPhi

open RamanujanLostNotebook.PartV

open Filter Topology
noncomputable section
set_option maxHeartbeats 1200000

private structure Disk (q : ℂ) : Prop where
  nz : q ≠ 0
  lt : ‖q‖ < 1

private def P (a q : ℂ) := ∏' i : ℕ, (1 - a * q ^ i)
private def J (q : ℂ) := P q q
private def sg (j : ℤ) : ℂ := (-1) ^ j

variable {q r x : ℂ}

private lemma Disk.pow (h : Disk q) {m : ℕ} (hm : 0 < m) : Disk (q ^ m) :=
  ⟨pow_ne_zero _ h.nz, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h.lt hm.ne'⟩

private lemma Disk.pos (h : Disk q) : 0 < ‖q‖ := norm_pos_iff.mpr h.nz

private lemma Disk.ne (h : Disk q) : 1 - q ≠ 0 :=
  sub_ne_zero.mpr fun e => h.lt.ne (e ▸ norm_one : ‖q‖ = 1)

private lemma Disk.fac (h : Disk q) (hx : ‖x‖ < 1) (n : ℕ) : 1 - x * q ^ n ≠ 0 := by
  refine sub_ne_zero.mpr fun he => ?_
  have : ‖x * q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) h.lt.le)) hx
  rw [← he, norm_one] at this
  exact lt_irrefl _ this

private lemma ps (a q : ℂ) (n : ℕ) :
    qPoch a q (n+1) = qPoch a q n * (1 - a * q^n) := Finset.prod_range_succ _ _

private lemma Disk.pm (h : Disk q) (a : ℂ) : Multipliable fun i : ℕ => 1 - a * q^i := by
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

private lemma sg_add (i j : ℤ) : sg (i+j) = sg i * sg j := zpow_add₀ (by norm_num) _ _
private lemma sg_neg (i : ℤ) : sg (-i) = sg i := by
  simp only [sg, zpow_neg, ← inv_zpow, inv_neg, inv_one]
private lemma sg_s (i : ℤ) : sg (i+1) = -sg i := by rw [sg_add]; simp [sg]
private lemma sg_n (i : ℤ) : ‖sg i‖ = 1 := by simp [sg, norm_zpow]

private lemma Disk.geo (h : Disk q) : Summable fun j : ℤ => ‖q‖ ^ |j| := by
  have ht := summable_geometric_of_lt_one (norm_nonneg q) h.lt
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using And.intro ht ht

private lemma Disk.gauss (h : Disk q) (a b c : ℤ) (ha : 0 < a) :
    Summable fun j : ℤ => ‖q‖ ^ (a*j^2+b*j+c) := by
  refine .of_nonneg_of_le (fun j => by exact zpow_nonneg (norm_nonneg _) _)
    (f := fun j => ‖q‖ ^ (c-(|b|+1)^2) * ‖q‖ ^ |j|) (fun j => ?_) (h.geo.mul_left _)
  rw [← zpow_add₀ h.pos.ne']
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  have hh := neg_abs_le (b*j)
  rw [abs_mul] at hh
  nlinarith [sq_abs j, sq_nonneg (|j| - (|b|+1)), sq_nonneg (|b|+1),
    mul_le_mul_of_nonneg_right ha (sq_nonneg j), abs_nonneg j,
    mul_nonneg (abs_nonneg b) (abs_nonneg j)]

-- The reciprocal factorial is zero off the nonnegative half-line.
private def Iq (q : ℂ) (i : ℤ) : ℂ := if 0 ≤ i then (qPoch q q i.toNat)⁻¹ else 0
private def K (q : ℂ) (n : ℕ) (j : ℤ) := Iq q (n+j) * Iq q (n-j)
private def M (q : ℂ) (n : ℕ) (a : ℤ → ℂ) := ∑' j, K q n j * a j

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

private lemma Disk.kstep (h : Disk q) (n : ℕ) (j : ℤ) :
    K q n j = K q (n+1) j * ((1-q^(n+1)*q^j)*(1-q^(n+1)*q^(-j))) := by
  unfold K
  rw [show (n:ℤ)+j = ((n+1:ℕ):ℤ)+j-1 by omega,
    show (n:ℤ)-j = ((n+1:ℕ):ℤ)-j-1 by omega, h.ip, h.ip,
    sub_eq_add_neg _ j, zpow_add₀ h.nz, zpow_add₀ h.nz, zpow_natCast]
  ring

private lemma Disk.ms (h : Disk q) (n : ℕ) (a : ℤ → ℂ) :
    M q n a = (1+(q^(n+1))^2)*M q (n+1) a - q^(n+1)*
      (M q (n+1) (fun j => q^j*a j) + M q (n+1) (fun j => q^(-j)*a j)) := by
  unfold M
  rw [← (ks ..).tsum_add (ks ..), ← tsum_mul_left, ← tsum_mul_left,
    ← ((ks ..).mul_left _).tsum_sub (((ks ..).add (ks ..)).mul_left _)]
  apply tsum_congr
  intro j
  have ht : q^j*q^(-j) = 1 := by rw [← zpow_add₀ h.nz]; simp
  rw [h.kstep]
  linear_combination K q (n+1) j * (q^(n+1))^2 * a j * ht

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
  · simpa only [K,sub_eq_add_neg] using
      (((h.klim j).mul (h.klim (-j))).mul_const (a j))
  exact Eventually.of_forall fun n j => by
    simp only [K,norm_mul]
    gcongr <;> apply hb

private def rect (q : ℂ) (b n : ℕ) :=
  q^(n*(n+b)) * Iq q n * Iq q (↑(n+b : ℕ))

private lemma Disk.inext (h : Disk q) (n : ℕ) :
    (1-q^(n+1))*Iq q (↑(n+1 : ℕ)) = Iq q n := by
  rw [← zpow_natCast, ← h.ip, show ((n+1:ℕ):ℤ)-1 = n by omega]

private lemma Disk.durfee (h : Disk q) (b : ℕ) : ∑' n, rect q b n = (J q)⁻¹ := by
  obtain ⟨B,hB,hb⟩ := h.ib
  have hg := (summable_geometric_of_lt_one (norm_nonneg q) h.lt).mul_right (B*B)
  have bound (d n : ℕ) : ‖rect q d n‖ ≤ ‖q‖^n * (B*B) := by
    simp only [rect,norm_mul,norm_pow,mul_assoc]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) h.lt.le (by
      cases n <;> nlinarith))
      (mul_le_mul (hb _) (hb _) (norm_nonneg _) hB) (by positivity) (by positivity)
  have hs (d) := hg.of_norm_bounded (bound d)
  have step (d : ℕ) : ∑' n, rect q d n = ∑' n, rect q (d+1) n := by
    let g := fun n : ℕ => (1-q^n)*rect q d n
    have gs : Summable g := by
      apply (hg.mul_left 2).of_norm_bounded
      intro n
      rw [show g n = _ from rfl, norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) (bound d n) (norm_nonneg _) (by positivity)
      rw [norm_one,norm_pow]
      linarith [pow_le_one₀ (norm_nonneg q) h.lt.le (n:=n)]
    have key (n : ℕ) : rect q d n - rect q (d+1) n = g n - g (n+1) := by
      have h1 := h.inext n
      have h2 := h.inext (n+d)
      simp only [g,rect, show n+(d+1)=n+d+1 by omega, show n+1+d=n+d+1 by omega,
        show n*(n+d+1) = n*(n+d)+n by ring,
        show (n+1)*(n+d+1) = n*(n+d)+n+(n+d+1) by ring, pow_add]
      rw [← h1, ← h2, pow_add q (n+d) 1, pow_succ]
      ring
    apply sub_eq_zero.mp
    rw [← (hs d).tsum_sub (hs (d+1))]
    simp_rw [key]
    rw [gs.tsum_sub ((summable_nat_add_iff 1).mpr gs), gs.tsum_eq_zero_add]
    simp [g]
  have const (d : ℕ) : ∑' n, rect q d n = ∑' n, rect q 0 n := by
    induction d with
    | zero => rfl
    | succ d ih => exact (step d).symm.trans ih
  have lim : Tendsto (fun d => ∑' n, rect q d n) atTop
      (𝓝 (∑' n : ℕ, if n = 0 then (J q)⁻¹ else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hg (fun n => ?_) (Eventually.of_forall bound)
    by_cases hn : n = 0
    · simpa [hn,rect,Iq,qPoch] using h.ilim
    have ht : Tendsto (fun d : ℕ => n*(n+d)) atTop atTop := by
      apply tendsto_atTop_mono (f := fun d => d) _ tendsto_id
      intro d
      nlinarith [Nat.one_le_iff_ne_zero.mpr hn]
    have hu := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.lt).comp ht
    simpa [hn,rect,Function.comp_def,add_comm n] using
      (hu.mul_const (Iq q n)).mul (h.ilim.comp (tendsto_add_atTop_nat n))
  rw [const]
  simp_rw [const] at lim
  simpa using tendsto_nhds_unique tendsto_const_nhds lim

private lemma Disk.bailey (h : Disk q) (a : ℤ → ℂ)
    (ha : Summable fun j : ℤ => q^(j^2)*a j) :
    J q * (∑' n : ℕ, q^(n^2)*M q n a) = ∑' j : ℤ, q^(j^2)*a j := by
  let f := fun (j : ℤ) (n : ℕ) => q^(n^2)*(K q n j * a j)
  obtain ⟨B,hB,hb⟩ := h.ib
  have hs : Summable (Function.uncurry f) := by
    have ht := (ha.norm.mul_right (B*B)).mul_of_nonneg
      h.geo (fun i => by dsimp; positivity) (fun i => by dsimp; positivity)
    apply (ht.comp_injective (i := fun p : ℤ × ℕ => (p.1, (p.2:ℤ)-p.1.natAbs))
      (by rintro ⟨i,n⟩ ⟨j,m⟩ e; simp at e; obtain ⟨rfl,e⟩ := e; simp_all)).of_norm_bounded
    rintro ⟨j,n⟩
    simp only [Function.comp_apply,Function.uncurry,f]
    by_cases hj : j.natAbs ≤ n
    · simp only [K,norm_mul,norm_pow,norm_zpow]
      have he : ‖q‖^(n^2) ≤ ‖q‖^(j^2)*‖q‖^|(n:ℤ)-j.natAbs| := by
        rw [← zpow_natCast, ← zpow_add₀ h.pos.ne']
        apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
        rw [Nat.cast_pow]
        rw [abs_of_nonneg (by omega : 0 ≤ (n:ℤ)-j.natAbs), ← sq_abs j, ← Int.natCast_natAbs]
        have hh : (j.natAbs:ℤ) ≤ n := by omega
        rcases eq_or_lt_of_le hh with e|e
        · rw [e]; simp
        nlinarith [show (j.natAbs:ℤ) ≥ 0 by omega, show (j.natAbs:ℤ)+1 ≤ n by omega]
      calc
        _ ≤ (‖q‖^(j^2)*‖q‖^|(n:ℤ)-j.natAbs|) * (B*B*‖a j‖) := by
          exact mul_le_mul he (mul_le_mul_of_nonneg_right
            (mul_le_mul (hb _) (hb _) (norm_nonneg _) hB) (norm_nonneg _)) (by positivity) (by positivity)
        _ = _ := by ring
    · have he : K q n j = 0 := by
        rcases le_total 0 ((n:ℤ)+j) with ht|ht
        · simp [K,Iq,show ¬j ≤ (n:ℤ) by omega]
        simp [K,Iq,show ¬0 ≤ (n:ℤ)+j by omega]
      rw [he,zero_mul,mul_zero,norm_zero]
      positivity
  have row (j : ℤ) : ∑' n, f j n = (J q)⁻¹ * (q^(j^2)*a j) := by
    let m := j.natAbs
    have he : j = m ∨ j = -(m:ℤ) := by dsimp [m]; omega
    have hk (n) : K q n j = K q n m := he.elim (by rintro e; rw [e])
      (by rintro e; rw [e,kneg])
    have hr : Summable (f j) := hs.comp_injective (i := fun n => (j,n)) (by simp [Function.Injective])
    rw [← hr.sum_add_tsum_nat_add m]
    have hz : ∑ i ∈ Finset.range m, f j i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      unfold f
      rw [hk]
      simp [K,Iq,show ¬(m:ℤ) ≤ i by omega]
    rw [hz,zero_add,← h.durfee (2*m),← tsum_mul_right]
    apply tsum_congr
    intro i
    have hj : j^2 = ((m^2:ℕ):ℤ) := by
      rw [Nat.cast_pow,show (m:ℤ)=|j| from Int.natCast_natAbs j,sq_abs]
    unfold f
    rw [hk]
    simp only [K,rect,hj,zpow_natCast,
      show ((i+m:ℕ):ℤ)+(m:ℤ) = ((i+2*m:ℕ):ℤ) by omega,
      show ((i+m:ℕ):ℤ)-(m:ℤ) = i by omega,
      show (i+m)^2 = i*(i+2*m)+m^2 by ring,pow_add]
    ring
  unfold M
  simp_rw [← tsum_mul_left (a := q^(_^2 : ℕ))]
  change J q * (∑' n, ∑' j, f j n) = _
  rw [hs.tsum_comm]
  simp_rw [row]
  rw [tsum_mul_left,mul_inv_cancel_left₀ h.jnz]

private lemma mneg (q : ℂ) (n : ℕ) (a : ℤ → ℂ) : M q n (fun j => a (-j)) = M q n a := by
  unfold M
  rw [← (Equiv.neg ℤ).tsum_eq (fun j => K q n j * a j)]
  simp only [Equiv.neg_apply, kneg]

private lemma Disk.kshift (h : Disk q) (n : ℕ) (j : ℤ) :
    K q n (j+1)*(1-q^n*q^(j+1)) = K q n j*(1-q^n*q^(-j)) := by
  rw [← zpow_natCast, ← zpow_add₀ h.nz, ← zpow_add₀ h.nz]
  unfold K
  rw [mul_right_comm, mul_comm (Iq q ((n:ℤ)+(j+1))), ← h.ip,
    show (n:ℤ)+(j+1)-1 = (n:ℤ)+j by ring, mul_assoc, mul_comm (Iq q ((n:ℤ)-j)),
    ← sub_eq_add_neg, ← h.ip, show (n:ℤ)-(j+1) = (n:ℤ)-j-1 by ring]

private lemma Disk.mshift (h : Disk q) (n : ℕ) (a : ℤ → ℂ) :
    M q n a - q^n*M q n (fun j => q^j*a j) =
      ∑' j : ℤ, K q n j * (1-q^n*q^(-j)) * a (j+1) := by
  unfold M
  rw [← tsum_mul_left, ← (ks ..).tsum_sub ((ks ..).mul_left _),
    ← (Equiv.addRight (1:ℤ)).tsum_eq]
  apply tsum_congr
  intro j
  rw [← h.kshift]
  simp only [Equiv.coe_addRight]
  ring

private lemma Disk.mratio (h : Disk q) {y : ℂ} (xy : x*y = q) (n : ℕ)
    (a : ℤ → ℂ) (ha : ∀ j, a (j+1) = -(x*q^j)*a j) :
    q * (1-y*q^n)*M q (n+1) (fun j => q^j*a j) =
      (q^2*q^n-y)*M q (n+1) a := by
  have e := h.mshift (n+1) a
  have e' : M q (n+1) a - q^(n+1)*M q (n+1) (fun j => q^j*a j) =
      x*q^(n+1)*M q (n+1) a - x*M q (n+1) (fun j => q^j*a j) := by
    rw [e]
    unfold M
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((ks ..).mul_left _).tsum_sub ((ks ..).mul_left _)]
    apply tsum_congr
    intro j
    rw [ha,zpow_neg]
    have := zpow_ne_zero j h.nz
    field_simp
    ring
  rw [pow_succ] at e'
  linear_combination y * e' - (M q (n+1) (fun j => q^j*a j) - q*q^n*M q (n+1) a) * xy

-- The finite triple product follows by the two adjacent moments of K.
private lemma Disk.triple (h : Disk q) {y : ℂ} (xy : x*y = q)
    (a : ℤ → ℂ) (ha : ∀ j, a (j+1) = -(x*q^j)*a j) (h0 : a 0 = 1)
    (hs : Summable a) : ∑' j, a j = J q * P x q * P y q := by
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
  have fin (n : ℕ) : qPoch q q (2*n) * M q n a = qPoch x q n * qPoch y q n := by
    induction n with
    | zero => simp [m0,h0,qPoch]
    | succ n ih =>
      have e := h.mratio xy n a ha
      have d := h.mratio ((mul_comm y x).trans xy) n (fun j => a (-j)) rev
      rw [mneg, show M q (n+1) (fun j => q^j*a (-j)) = M q (n+1) (fun j => q^(-j)*a j) by
        simpa using mneg q (n+1) (fun j => q^(-j)*a j)] at d
      have k := h.ms n a
      rw [pow_succ] at k
      have l : (1-q*(q^n)^2)*(1-q^2*(q^n)^2)*M q (n+1) a =
          (1-x*q^n)*(1-y*q^n)*M q n a := by
        linear_combination -(1-x*q^n)*(1-y*q^n)*k + q^n*(1-x*q^n)*e + q^n*(1-y*q^n)*d +
          ((q^n)^2-q^2*(q^n)^4)*M q (n+1) a * xy
      rw [Nat.mul_succ,ps,ps,ps,ps,pow_succ, pow_mul' q 2 n]
      linear_combination qPoch q q (2*n)*l + (1-x*q^n)*(1-y*q^n)*ih
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ 2*i; omega) tendsto_id
  have hl := tendsto_nhds_unique (((h.plim q).comp ht).mul (h.ml hs))
    (((h.plim x).mul (h.plim y)).congr' (Eventually.of_forall fun n => (fin n).symm))
  change J q * _ = _ at hl
  rw [mul_assoc, ← hl]
  have := h.jnz
  field_simp

private lemma Disk.reflection (h : Disk q) (n : ℕ) (a : ℤ → ℂ)
    (ha : ∀ j : ℤ, q^(-(j+1))*a (-(j+1)) = -(q^j*a j)) :
    M q n (fun j => q^j*a j) = q^n*M q n a := by
  let g := fun j : ℤ => K q n j * (1-q^n*q^(-j)) * (q^j*a j)
  have e : ∑' j, g j = -∑' j, g j := by
    conv_lhs => rw [← (Equiv.subLeft (-1:ℤ)).tsum_eq g]
    rw [← tsum_neg]
    apply tsum_congr
    intro j
    change g (-1-j) = -g j
    rw [show -1-j = -(j+1) by ring]
    unfold g
    rw [ha,kneg,neg_neg,h.kshift]
    ring
  have d : M q n (fun j => q^j*a j) - q^n*M q n a = ∑' j, g j := by
    unfold M
    rw [← tsum_mul_left, ← (ks ..).tsum_sub ((ks ..).mul_left _)]
    apply tsum_congr
    intro j
    unfold g
    rw [zpow_neg]
    have := zpow_ne_zero j h.nz
    field_simp
  linear_combination d + e/2

private def ej (r : ℂ) (j : ℤ) := sg j * r^(j^2-j)

private lemma zp (r : ℂ) (a : ℕ) (j : ℤ) : (r^a)^j = r^((a:ℤ)*j) := by
  rw [zpow_mul,zpow_natCast]

private lemma Disk.em (h : Disk r) (n : ℕ) :
    M (r^2) (n+1) (ej r) = 0 := by
  have g := h.pow (m:=2) (by decide)
  have e := g.reflection (n+1) (ej r) (by
    intro j
    simp only [ej,sg_neg,sg_s,neg_mul,mul_neg,zp]
    simp only [mul_left_comm _ (sg j), ← zpow_add₀ h.nz]
    ring_nf)
  have rev (j : ℤ) : (r^2)^j * ej r j = ej r (-j) := by
    simp only [ej,sg_neg,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf
  simp_rw [rev] at e
  rw [mneg] at e
  exact (mul_eq_zero.mp (show (1-(r^2)^(n+1))*M (r^2) (n+1) (ej r) = 0 by
    linear_combination e)).resolve_left (g.pow (by omega)).ne

private lemma Disk.pair (h : Disk r) (e : ℂ) (a : ℤ → ℂ) (h0 : a 0 = 1)
    (hs : ∀ j : ℤ, (r^2)^(-(j+1))*a (-(j+1)) = -((r^2)^j*a j))
    (ht : ∀ j : ℤ, (r^2)^(-j)*a j + e*a (-j) = (1+e)*ej r j) (n : ℕ) :
    qPoch (-(e*r^2)) (r^2) n * M (r^2) n a = 1 := by
  induction n with
  | zero => simp [m0,h0,qPoch]
  | succ n ih =>
    have g := h.pow (m:=2) (by decide)
    have u : M (r^2) (n+1) (fun j => (r^2)^(-j)*a j) + e*M (r^2) (n+1) a =
        (1+e)*M (r^2) (n+1) (ej r) := by
      rw [← mneg _ _ a]
      unfold M
      rw [← tsum_mul_left, ← tsum_mul_left, ← (ks ..).tsum_add ((ks ..).mul_left _)]
      apply tsum_congr
      intro j
      linear_combination K (r^2) (n+1) j * ht j
    rw [h.em,mul_zero] at u
    rw [g.ms, g.reflection _ a hs, eq_neg_of_add_eq_zero_left u] at ih
    rw [ps]
    linear_combination ih

private lemma Disk.invBound (h : Disk q) {y : ℂ} (hx : Disk x) (hy : Disk y) (xy : x*y=q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ, 1-x*q^j ≠ 0 ∧ ‖(1-x*q^j)⁻¹‖ ≤ B := by
  have hp : 0 < 1-‖x‖ := sub_pos.mpr hx.lt
  have hp' : 0 < 1-‖y‖ := sub_pos.mpr hy.lt
  refine ⟨(1-‖x‖)⁻¹ + (1-‖y‖)⁻¹, by positivity, fun j => ?_⟩
  have est (a : ℂ) (n : ℕ) : 1-‖a‖ ≤ ‖1-a*q^n‖ := by
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_one,norm_mul,norm_pow]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h.lt.le)
  rcases le_or_gt 0 j with hj|hj
  · lift j to ℕ using hj
    rw [zpow_natCast,norm_inv]
    exact ⟨h.fac hx.lt _, le_add_of_le_of_nonneg
      (by simpa [one_div] using one_div_le_one_div_of_le hp (est x j)) (by positivity)⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, j = -((n+1:ℕ):ℤ) := ⟨(-j-1).toNat,by omega⟩
  have he : (1-x*q^j)*(y*q^n) = -(1-y*q^n) := by
    rw [hn,zpow_neg,zpow_natCast,pow_succ]
    have := h.nz
    field_simp
    linear_combination -xy
  have hh := congrArg norm he
  rw [norm_mul,norm_neg] at hh
  have hl : 1-‖y‖ ≤ ‖1-x*q^j‖ := by
    apply (est y n).trans
    rw [← hh,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) h.lt.le)).trans hy.lt.le)
  rw [norm_inv]
  exact ⟨norm_pos_iff.mp (hp'.trans_le hl), le_add_of_nonneg_of_le (by positivity)
    (by simpa [one_div] using one_div_le_one_div_of_le hp' hl)⟩

private def rankA (r x : ℂ) (j : ℤ) := ej r (-j) / (1-x*(r^2)^j)

private lemma Disk.rankM (h : Disk r) {y : ℂ} (hx : Disk x) (hy : Disk y)
    (xy : x*y=r^2) (n : ℕ) :
    qPoch x (r^2) (n+1) * qPoch y (r^2) n * M (r^2) n (rankA r x) = 1 := by
  have g := h.pow (m:=2) (by decide)
  obtain ⟨_,_,hz⟩ := g.invBound hx hy xy
  induction n with
  | zero => simp [m0,rankA,ej,sg,qPoch,hx.ne]
  | succ n ih =>
    let a := rankA r x
    have ep : M (r^2) (n+1) a - x*M (r^2) (n+1) (fun j => (r^2)^j*a j) =
        M (r^2) (n+1) (fun j => ej r (-j)) := by
      unfold M
      rw [← tsum_mul_left, ← (ks ..).tsum_sub ((ks ..).mul_left _)]
      apply tsum_congr
      intro j
      have := (hz j).1
      unfold a rankA
      field_simp
    have en : M (r^2) (n+1) (fun j => (r^2)^(-j)*a j) - x*M (r^2) (n+1) a =
        M (r^2) (n+1) (ej r) := by
      unfold M
      rw [← tsum_mul_left, ← (ks ..).tsum_sub ((ks ..).mul_left _)]
      apply tsum_congr
      intro j
      have e : (r^2)^(-j) * ej r (-j) = ej r j := by
        simp only [ej,sg_neg,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
        ring_nf
      have h1 := (hz j).1
      unfold a rankA
      field_simp
      rw [← e,zpow_neg]
      have := zpow_ne_zero j g.nz
      field_simp
    rw [mneg,h.em] at ep
    rw [h.em] at en
    have k : M (r^2) n a = (1-x*(r^2)^(n+1))*(1-y*(r^2)^n)*M (r^2) (n+1) a := by
      linear_combination g.ms n a + y*(r^2)^n * ep - (r^2)^(n+1)*en +
        ((r^2)^n * M (r^2) (n+1) (fun j => (r^2)^j*a j) -
        (r^2)^(2*n+1)*M (r^2) (n+1) a) * xy
    rw [ps _ _ (n+1),ps y]
    rw [k] at ih
    unfold a at ih
    linear_combination ih

private def Gs (r : ℂ) (a b j : ℤ) := sg j * r^(a*j^2+b*j)
private def Gu (r : ℂ) (a b j : ℤ) := r^(a*j^2+b*j)

private lemma Disk.gu (h : Disk r) (a b : ℤ) (ha : 0 < a) : Summable (Gu r a b) := by
  apply Summable.of_norm
  simpa [Gu,norm_zpow] using h.gauss a b 0 ha

private lemma Disk.gs (h : Disk r) (a b : ℤ) (ha : 0 < a) : Summable (Gs r a b) := by
  apply Summable.of_norm
  simpa [Gs,norm_zpow,norm_mul,sg_n] using h.gauss a b 0 ha

private lemma Disk.ts (h : Disk r) (a b c : ℕ) (ha : 0 < a) (hc : b+c=2*a) :
    ∑' j, Gs r a ((b:ℤ)-a) j = J (r^(2*a))*P (r^b) (r^(2*a))*P (r^c) (r^(2*a)) := by
  apply (h.pow (by omega : 0 < 2*a)).triple (by rw [← pow_add,hc]) _ _ _
    (h.gs _ _ (by omega))
  · intro j
    rw [Gs,Gs,sg_s,zp,← zpow_natCast r b, ← zpow_add₀ h.nz,neg_mul,neg_mul,
      mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    push_cast
    ring_nf
  simp [Gs,sg]

private lemma Disk.tu (h : Disk r) (a b c : ℕ) (ha : 0 < a) (hc : b+c=2*a) :
    ∑' j, Gu r a ((b:ℤ)-a) j = J (r^(2*a))*P (-(r^b)) (r^(2*a))*P (-(r^c)) (r^(2*a)) := by
  apply (h.pow (by omega : 0 < 2*a)).triple (by rw [neg_mul_neg,← pow_add,hc]) _ _ _
    (h.gu _ _ (by omega))
  · intro j
    rw [Gu,Gu,zp,← zpow_natCast r b,neg_mul (r^(_ : ℤ)),neg_neg,← zpow_add₀ h.nz,← zpow_add₀ h.nz]
    push_cast
    ring_nf
  simp [Gu]

private lemma Disk.pent (h : Disk r) : ∑' j, Gs r 3 (-1) j = J (r^2) := by
  have he (j : ℤ) : (r^2)^(j^2)*ej r j = Gs r 3 (-1) j := by
    rw [ej,Gs,zp,mul_left_comm,← zpow_add₀ h.nz]
    ring_nf
  have e := (h.pow (m:=2) (by decide)).bailey (ej r) (by
    simp_rw [he]; exact h.gs _ _ (by decide))
  simp_rw [he] at e
  rw [← e,tsum_eq_single 0]
  · simp [m0,ej,sg]
  rintro (_|n) hn
  · contradiction
  rw [h.em, mul_zero]

-- Oriented alternating interval sum, including its reflection across -1/2.
private def Cn (r : ℂ) (n : ℕ) :=
  1 + ∑ i ∈ Finset.range n, 2 * sg ((i:ℤ)+1) * r^(-2*((i:ℤ)+1)^2)
private def C (r : ℂ) (j : ℤ) := if 0 ≤ j then Cn r j.toNat else -Cn r (-j-1).toNat

private lemma cz (r : ℂ) : C r 0 = 1 := by simp [C,Cn]
private lemma cr (r : ℂ) (j : ℤ) : C r (-(j+1)) = -C r j := by
  unfold C
  split_ifs <;> first | omega | simp [show -(j+1) = -j-1 by ring]

private lemma cd (r : ℂ) (j : ℤ) :
    C r j - C r (j-1) = 2 * sg j * r^(-2*j^2) := by
  have ht (i : ℤ) (hi : 0 < i) : C r i - C r (i-1) = 2 * sg i * r^(-2*i^2) := by
    obtain ⟨n,hn⟩ : ∃ n : ℕ, i = (n:ℤ)+1 := ⟨(i-1).toNat,by omega⟩
    subst i
    simp [C,Cn,hi.le,Int.toNat_add,Finset.sum_range_succ]
  rcases lt_trichotomy 0 j with hj|rfl|hj
  · exact ht _ hj
  · norm_num [C,Cn,sg]
  have e := ht (-j) (by omega)
  rw [show -j = -(j-1+1) by ring, cr, show -(j-1+1)-1 = -(j+1) by ring, cr,
    sg_neg,sub_add_cancel,neg_sq] at e
  linear_combination e

private lemma Disk.cb (h : Disk r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℤ, ‖C r j‖ ≤ B * ‖r‖^(-2*j^2) := by
  let B := 2/(1-‖r‖)
  have hb : 0 < B := div_pos (by norm_num) (sub_pos.mpr h.lt)
  have eq : B*(1-‖r‖) = 2 := div_mul_cancel₀ _ (sub_pos.mpr h.lt).ne'
  have ht (n : ℕ) : ‖C r n‖ ≤ B * ‖r‖^(-2*(n:ℤ)^2) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,cz,norm_one,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,mul_zero,zpow_zero,mul_one]
      nlinarith [norm_nonneg r]
    | succ n ih =>
      have e := cd r (n+1)
      rw [add_sub_cancel_right,sub_eq_iff_eq_add] at e
      rw [Nat.cast_succ,e]
      apply (norm_add_le ..).trans
      rw [norm_mul,norm_mul,sg_n,norm_zpow,show ‖(2:ℂ)‖ = 2 by norm_num,mul_one]
      have u : ‖r‖^(-2*(n:ℤ)^2) ≤ ‖r‖*‖r‖^(-2*((n:ℤ)+1)^2) := by
        rw [← zpow_add_one₀ h.pos.ne' _ |>.trans (mul_comm _ _)]
        apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
        nlinarith [show (0:ℤ) ≤ n by omega]
      apply (add_le_add le_rfl (ih.trans (mul_le_mul_of_nonneg_left u hb.le))).trans
      exact le_of_eq (by linear_combination -‖r‖^(-2*((n:ℤ)+1)^2)*eq)
  refine ⟨B,hb.le,fun j => ?_⟩
  rcases le_or_gt 0 j with hj|hj
  · simpa [hj] using ht j.toNat
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = -((n:ℤ)+1) := ⟨(-j-1).toNat,by omega⟩
  rw [cr,norm_neg]
  apply (ht n).trans
  apply mul_le_mul_of_nonneg_left _ hb.le
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  nlinarith

private def T (r : ℂ) := Gu r 5 1
private def U (r : ℂ) (k : ℤ) := ∑' n, T r n * C r (n-k)

private lemma Disk.us (h : Disk r) (k : ℤ) :
    Summable fun n => T r n * C r (n-k) := by
  obtain ⟨B,_,hb⟩ := h.cb
  apply ((h.gauss 3 (1+4*k) (-2*k^2) (by decide)).mul_left B).of_norm_bounded
  intro j
  simp only [T,Gu,norm_mul,norm_zpow]
  apply (mul_le_mul_of_nonneg_left (hb _) (zpow_nonneg (norm_nonneg _) _)).trans
  rw [mul_left_comm,← zpow_add₀ h.pos.ne']
  exact le_of_eq (by ring_nf)

private lemma Disk.mock (h : Disk r) : J (r^2)*mockF0 (r^2) = U r 0 := by
  let a := fun j : ℤ => r^(3*j^2+j) * C r j
  have ht (j : ℤ) : (r^2)^(j^2)*a j = T r j*C r (j-0) := by
    simp only [a,T,Gu,sub_zero,zp,← mul_assoc,← zpow_add₀ h.nz]
    ring_nf
  have hm := h.pair 1 a (by simp [a,cz]) (by
    intro j
    simp only [a,cr,mul_neg,zp,← mul_assoc,← zpow_add₀ h.nz]
    ring_nf) (by
    intro j
    have e := cd r j
    rw [show j-1 = -(-j+1) by ring, cr, sub_neg_eq_add] at e
    simp only [a,zp,one_mul,← mul_assoc,← zpow_add₀ h.nz]
    rw [show (↑(2:ℕ):ℤ)* -j + (3*j^2+j) = 3*(-j)^2+ -j by ring,
      ← mul_add,e,ej]
    rw [mul_left_comm _ (2*sg j),← zpow_add₀ h.nz]
    ring_nf)
  have e := (h.pow (m:=2) (by decide)).bailey a (by simp_rw [ht]; exact h.us 0)
  simp_rw [ht] at e
  rw [← show J (r^2)*(∑' n : ℕ, (r^2)^(n^2)*M (r^2) n a) = U r 0 from e]
  unfold mockF0
  congr 1
  apply tsum_congr
  intro n
  have hn := hm n
  rw [one_mul] at hn
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hn]

private lemma Disk.rogers (h : Disk r) : J (r^2)*rrG (r^2) = ∑' j, Gs r 5 1 j := by
  let a := Gs r 3 1
  have ht (j : ℤ) : (r^2)^(j^2)*a j = Gs r 5 1 j := by
    simp only [a,Gs,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf
  have hm := h.pair (-1) a (by simp [a,Gs,sg]) (by
    intro j
    simp only [a,Gs,sg_neg,sg_s,neg_mul,mul_neg,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf) (by
    intro j
    simp only [a,Gs,sg_neg,zp,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf)
  have e := (h.pow (m:=2) (by decide)).bailey a (by simp_rw [ht]; exact h.gs _ _ (by decide))
  simp_rw [ht] at e
  rw [← e]
  unfold rrG
  congr 1
  apply tsum_congr
  intro n
  have hn := hm n
  rw [neg_one_mul,neg_neg] at hn
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hn]

-- The boundary terms of the two bilateral recurrences.
private def V (r : ℂ) := Gu r 5 (-3)
private def Nw (r : ℂ) := Gs r 10 4
private def z (r : ℂ) (j : ℤ) := r^(4+20*j)
private def Lw (r : ℂ) (j : ℤ) := Nw r j / (1-z r j)
private def Ls (r : ℂ) (j : ℤ) := 2*Lw r j - Nw r j
private def A (r : ℂ) (k : ℤ) :=
  ∑' j : ℤ, sg (j-k)*r^(3*j^2+(4*k+1)*j+3*k^2+k)
private def H (r : ℂ) (k : ℤ) := ∑' j, V r (k-2*j)*Nw r j
private def Bk (r : ℂ) (k : ℤ) := ∑' j, V r (k-2*j)*Lw r j

private lemma Disk.zid (h : Disk r) (j : ℤ) : z r j = r^4 * (r^20)^j := by
  rw [z,zp,← zpow_natCast r 4,← zpow_add₀ h.nz]
  norm_num

private lemma Disk.zb (h : Disk r) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ j : ℤ, 1-z r j ≠ 0 ∧ ‖(1-z r j)⁻¹‖ ≤ B := by
  simp_rw [h.zid]
  exact (h.pow (by decide)).invBound (h.pow (by decide)) (h.pow (m:=16) (by decide))
    (by rw [← pow_add])

private lemma Disk.lws (h : Disk r) : Summable (Lw r) := by
  obtain ⟨B,_,hb⟩ := h.zb
  apply ((h.gs 10 4 (by decide)).norm.mul_right B).of_norm_bounded
  intro j
  rw [Lw,div_eq_mul_inv,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb j).2 (norm_nonneg _)

private lemma Disk.hform (h : Disk r) (k : ℤ) :
    H r k = ∑' j : ℤ, sg j*r^(30*j^2+(10-20*k)*j+5*k^2-3*k) := by
  apply tsum_congr
  intro j
  unfold V Gu Nw Gs
  rw [mul_left_comm,← zpow_add₀ h.nz]
  ring_nf

private lemma Disk.as3 (h : Disk r) (k : ℤ) :
    A r (k+3) = -r^(10*k+16) * A r k := by
  unfold A
  rw [← (Equiv.addRight (-2:ℤ)).tsum_eq,← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [Equiv.coe_addRight]
  rw [show j + -2 - (k+3) = j-k+ -5 by ring,sg_add,show sg (-5) = -1 by norm_num [sg],
    mul_neg_one,neg_mul,neg_mul,mul_left_comm,← zpow_add₀ h.nz]
  ring_nf

private lemma Disk.hs3 (h : Disk r) (k : ℤ) :
    H r (k+3) = -r^(10*k+16) * H r k := by
  rw [h.hform,h.hform,← (Equiv.addRight (1:ℤ)).tsum_eq,← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [Equiv.coe_addRight,sg_s,neg_mul]
  rw [mul_left_comm _ (sg j),← zpow_add₀ h.nz]
  ring_nf

private lemma antiSum (f : ℤ → ℂ) (e : ℤ ≃ ℤ) (he : ∀ j, f (e j) = - f j) :
    ∑' j, f j = 0 := by
  have l := e.tsum_eq f
  simp_rw [he,tsum_neg] at l
  linear_combination -l/2

private lemma Disk.boundary (h : Disk r) (k : ℤ) :
    J (r^20)*A r k = J (r^2)*H r k := by
  have p : ∑' j, Gs r 30 (-10) j = J (r^20) := by
    have e := (h.pow (m:=10) (by decide)).pent
    rw [← pow_mul] at e
    rw [← e]
    apply tsum_congr
    intro j
    simp only [Gs,zp]
    ring_nf
  let ok := fun i => J (r^20)*A r i = J (r^2)*H r i
  have zero : ok 0 := by
    have e : A r 0 = J (r^2) := by
      rw [← h.pent]
      unfold A
      rw [← (Equiv.neg ℤ).tsum_eq]
      apply tsum_congr
      intro j
      simp only [Equiv.neg_apply,sub_zero,sg_neg,Gs]
      ring_nf
    have u : H r 0 = J (r^20) := by
      rw [h.hform,← p,← (Equiv.neg ℤ).tsum_eq]
      apply tsum_congr
      intro j
      simp only [Equiv.neg_apply,sg_neg,Gs]
      ring_nf
    unfold ok
    rw [e,u,mul_comm]
  have one : ok 1 := by
    have e : A r 1 = r^(2:ℤ)*J (r^2) := by
      unfold A
      rw [← h.pent,← (Equiv.addRight (-1:ℤ)).tsum_eq,← tsum_mul_left]
      apply tsum_congr
      intro j
      simp only [Equiv.coe_addRight,Gs]
      rw [show j + -1 -1 = j + -2 by ring,sg_add,show sg (-2)=1 by norm_num [sg],
        mul_one,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
      ring_nf
    have u : H r 1 = r^(2:ℤ)*J (r^20) := by
      rw [h.hform,← p,← tsum_mul_left]
      apply tsum_congr
      intro j
      rw [Gs,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
      ring_nf
    unfold ok
    rw [e,u]
    ring
  have two : ok 2 := by
    have e : A r 2 = 0 := by
      apply antiSum _ (Equiv.subLeft (-3:ℤ))
      intro j
      simp only [show (Equiv.subLeft (-3:ℤ)) j = -3-j from rfl]
      rw [show -3-j-2 = -(j-2)+ -7 by ring,sg_add,sg_neg,show sg (-7) = -1 by norm_num [sg]]
      ring_nf
    have u : H r 2 = 0 := by
      rw [h.hform]
      apply antiSum _ (Equiv.subLeft (1:ℤ))
      intro j
      simp only [show (Equiv.subLeft (1:ℤ)) j = 1-j from rfl]
      rw [sub_eq_add_neg,sg_add,sg_neg,show sg 1 = -1 by simp [sg]]
      ring_nf
    unfold ok
    rw [e,u,mul_zero,mul_zero]
  have step (i) : ok (i+3) ↔ ok i := by
    unfold ok
    rw [h.as3,h.hs3,mul_left_comm,mul_left_comm (J (r^2)),
      mul_right_inj' (neg_ne_zero.mpr (zpow_ne_zero _ h.nz))]
  have base (d : ℤ) (hd : 0 ≤ d) (hu : d < 3) : ok d := by
    interval_cases d <;> assumption
  suffices ∀ n : ℤ, ok (k%3 + 3*n) by
    simpa [Int.emod_add_mul_ediv] using this (k/3)
  intro n
  induction n using Int.induction_on with
  | zero => simpa using base (k%3) (by omega) (by omega)
  | succ n ih => rw [show k%3+3*((n:ℤ)+1)=k%3+3*n+3 by ring]; exact (step _).mpr ih
  | pred n ih => apply (step _).mp; rw [show k%3+3*(-(n:ℤ)-1)+3=k%3+3*(-(n:ℤ)) by ring]; exact ih

private lemma Disk.vs (h : Disk r) {f : ℤ → ℂ} (hf : Summable f) :
    Summable (Function.uncurry (fun k j => V r (k-2*j)*f j)) := by
  have hv : Summable (V r) := h.gu _ _ (by decide)
  exact (hv.norm.mul_norm hf.norm).of_norm.comp_injective
    (i := fun p : ℤ × ℤ => (p.1-2*p.2,p.2)) (by
      rintro ⟨a,b⟩ ⟨c,d⟩ e
      simp at e ⊢
      omega)

private lemma Disk.vb (h : Disk r) (k : ℤ) :
    Summable fun j => V r (k-2*j)*Lw r j := (h.vs h.lws).prod_factor k
private lemma Disk.vh (h : Disk r) (k : ℤ) :
    Summable fun j => V r (k-2*j)*Nw r j := (h.vs (h.gs 10 4 (by decide))).prod_factor k

private lemma Disk.b0 (h : Disk r) :
    Bk r 0 = J (r^20)*(1+mtcPhi ((r^2)^2)) := by
  have g := h.pow (m:=10) (by decide)
  have eq : (r^10)^2 = r^20 := by rw [← pow_mul]
  have xy : r^4*r^16=(r^10)^2 := by rw [eq,← pow_add]
  have e (j : ℤ) : ((r^10)^2)^(j^2)*rankA (r^10) (r^4) j = V r (0-2*j)*Lw r j := by
    simp only [rankA,Lw,ej,V,Gu,Nw,Gs,h.zid,eq,zp,sg_neg,← mul_div_assoc,
      mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf
  have t := (g.pow (m:=2) (by decide)).bailey (rankA (r^10) (r^4)) (by
    simp_rw [e]; exact h.vb 0)
  simp_rw [e] at t
  unfold Bk
  rw [← t,eq]
  unfold mtcPhi
  rw [← add_assoc,add_neg_cancel,zero_add]
  congr 1
  apply tsum_congr
  intro n
  have hm := g.rankM (h.pow (by decide)) (h.pow (by decide)) xy n
  rw [eq] at hm
  rw [div_eq_mul_inv,← inv_eq_of_mul_eq_one_right hm]
  ring_nf

private lemma Disk.usub (h : Disk r) (k : ℤ) :
    T r k * (U r k-U r (k+1)) = 2*A r k := by
  unfold U A
  rw [← (h.us k).tsum_sub (h.us (k+1)),← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [← mul_sub,show j-(k+1)=j-k-1 by ring,cd]
  unfold T Gu
  rw [mul_left_comm _ (2*sg (j-k)),mul_left_comm _ (2*sg (j-k)),
    ← zpow_add₀ h.nz,← zpow_add₀ h.nz]
  ring_nf

private lemma Disk.bsub (h : Disk r) (k : ℤ) :
    T r (k-1)*(Bk r k-H r k) = T r k*Bk r (k-1) := by
  unfold Bk H
  rw [← (h.vb k).tsum_sub (h.vh k),← tsum_mul_left,← tsum_mul_left]
  apply tsum_congr
  intro j
  have e : Lw r j-Nw r j = z r j*Lw r j := by
    obtain ⟨_,_,hb⟩ := h.zb
    have := (hb j).1
    unfold Lw
    field_simp
    ring
  rw [← mul_sub,e]
  simp only [T,Gu,V,z,← mul_assoc,← zpow_add₀ h.nz]
  ring_nf

private lemma Disk.tnz (h : Disk r) (k) : T r k ≠ 0 := zpow_ne_zero _ h.nz

private lemma Disk.balance (h : Disk r) (k : ℤ) :
    J (r^20)*(T r k*(U r k+U r (k+1))) + 2*J (r^2)*(2*Bk r k-H r k) =
      2*J (r^20)*(U r 0+2*J (r^2)*mtcPhi ((r^2)^2))*T r k := by
  let F := fun i : ℤ => J (r^20)*U r (i+1) + 2*J (r^2)*(Bk r i/T r i)
  have sub (i : ℤ) : J (r^20)*(T r i*(U r i-U r (i+1))) = 2*J (r^2)*H r i := by
    rw [h.usub,mul_left_comm, h.boundary]
    ring
  have step (i : ℤ) : F i = F (i-1) := by
    have e : Bk r i/T r i - Bk r (i-1)/T r (i-1) = H r i/T r i := by
      have := h.tnz i
      have := h.tnz (i-1)
      field_simp
      linear_combination h.bsub i
    unfold F
    rw [sub_add_cancel]
    have ht := h.tnz i
    rw [sub_eq_iff_eq_add.mp e]
    have s : J (r^20)*(U r i-U r (i+1)) = 2*J (r^2)*(H r i/T r i) := by
      apply mul_left_cancel₀ ht
      rw [mul_left_comm _ (2*J _),mul_div_cancel₀ _ ht,mul_left_comm,h.usub,mul_left_comm,h.boundary]
      ring
    linear_combination -s
  have eq : F k = F 0 := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [step,add_sub_cancel_right,ih]
    | pred n ih => rw [← step,ih]
  have e0 : H r 0 = J (r^20) := by
    have e := h.boundary 0
    have a : A r 0 = J (r^2) := by
      unfold A
      rw [← h.pent,← (Equiv.neg ℤ).tsum_eq]
      apply tsum_congr
      intro j
      simp only [Equiv.neg_apply,sub_zero,sg_neg,Gs]
      ring_nf
    rw [a,mul_comm] at e
    exact (mul_left_cancel₀ (h.pow (by decide)).jnz e).symm
  have s0 := sub 0
  have t0 : T r 0 = 1 := by simp [T,Gu]
  rw [t0,e0,one_mul] at s0
  unfold F at eq
  rw [t0,div_one,h.b0] at eq
  have ht := h.tnz k
  have e1 := congrArg (fun v => T r k*v) eq
  rw [mul_add,mul_left_comm (T r k) (2*J _),mul_div_cancel₀ _ ht] at e1
  linear_combination 2*e1 + sub k - 2*T r k*s0

private def D (r : ℂ) (k j : ℤ) := T r k*T r j*C r (j-k)

private lemma Disk.ds (h : Disk r) : Summable (Function.uncurry (D r)) := by
  obtain ⟨B,hB,hb⟩ := h.cb
  have g := h.gauss 1 1 0 (by decide)
  have hg := g.mul_of_nonneg g (fun i => by dsimp; positivity) (fun i => by dsimp; positivity)
  apply (hg.mul_right B).of_norm_bounded
  rintro ⟨k,j⟩
  simp only [Function.uncurry,D,T,Gu,norm_mul,norm_zpow]
  apply (mul_le_mul_of_nonneg_left (hb _) (by positivity)).trans
  rw [mul_comm B,← mul_assoc,← zpow_add₀ h.pos.ne',← zpow_add₀ h.pos.ne',← zpow_add₀ h.pos.ne']
  apply mul_le_mul_of_nonneg_right _ hB
  apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
  nlinarith [sq_nonneg (j+k)]

private lemma Disk.cancel (h : Disk r) :
    HasSum (fun k => T r k*(U r k+U r (k+1))) 0 := by
  have hs := h.ds
  have e := hs.prod.hasSum.sub hs.prod_symm.prod.hasSum
  have u : (∑' k, ∑' n, D r n k) = ∑' n, ∑' k, D r n k := hs.tsum_comm
  change HasSum (fun k => (∑' n, D r k n) - ∑' n, D r n k)
    ((∑' k, ∑' n, D r k n) - ∑' k, ∑' n, D r n k) at e
  rw [u,sub_self] at e
  convert e using 1
  ext1 k
  unfold U D
  rw [mul_add,← tsum_mul_left,← tsum_mul_left,sub_eq_add_neg,← tsum_neg]
  congr 1
  · apply tsum_congr; intro j; ring
  apply tsum_congr
  intro j
  rw [show j-(k+1) = -(k-j+1) by ring,cr]
  ring

private lemma Disk.combine (h : Disk r) :
    (∑' j, V r j)*(∑' j, Ls r j) = J (r^20)*(mockF0 (r^2)+2*mtcPhi ((r^2)^2))*
      ∑' k, T r k := by
  have ls : Summable (Ls r) := (h.lws.mul_left 2).sub (h.gs _ _ (by decide))
  have p : HasSum (fun k => 2*Bk r k-H r k) ((∑' j, V r j)*(∑' j, Ls r j)) := by
    have e := h.vs ls
    have u : (∑' k, ∑' j, V r (k-2*j)*Ls r j) = (∑' j, V r j)*(∑' j, Ls r j) := by
      rw [← e.tsum_comm,← tsum_mul_left]
      apply tsum_congr
      intro j
      rw [tsum_mul_right]
      exact congrArg (· * Ls r j) ((Equiv.subRight (2*j)).tsum_eq (V r))
    rw [← u]
    apply e.prod.hasSum.congr_fun
    intro k
    unfold Bk H
    rw [← tsum_mul_left, ← ((h.vb k).mul_left _).tsum_sub (h.vh k)]
    apply tsum_congr
    intro j
    simp only [Function.uncurry,Ls]
    ring
  have v := ((h.cancel.mul_left (J (r^20))).add (p.mul_left (2*J (r^2))))
  have t : Summable (T r) := h.gu _ _ (by decide)
  have eq := v.unique ((t.hasSum.mul_left
    (2*J (r^20)*(U r 0+2*J (r^2)*mtcPhi ((r^2)^2)))).congr_fun (h.balance))
  rw [← h.mock] at eq
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (h.pow (m:=2) (by decide)).jnz)
  linear_combination eq

-- Finite symmetric Laurent polynomials evaluated along a geometric progression.
private def cut (r : ℂ) (d j : ℤ) (n : ℕ) :=
  qPoch (r^(d+20*j+20)) (r^20) n
private def capP (r : ℂ) (d j : ℤ) := P (r^(d+20*j+20)) (r^20)
private def w (r : ℂ) (d k j : ℤ) :=
  r^(20*j^2+(2*d-10+20*k)*j+d*k)
private def wN (r : ℂ) (d : ℤ) (n : ℕ) (k j : ℤ) :=
  w r d k j * cut r d j n * cut r (-d) (-j) n
private def Y (r : ℂ) (d : ℤ) (n : ℕ) (k : ℤ) :=
  (∑' j, wN r d n k j) + ∑' j, wN r d n (1-k) j
private def Yinf (r : ℂ) (d : ℤ) :=
  ∑' j, (w r d 0 j + w r d 1 j) * capP r d j * capP r (-d) (-j)

private def boundP (r : ℂ) := Real.exp (∑' i : ℤ, ‖r‖^|i|)
private def loss (j : ℤ) := -10*(min 0 j)^2

private lemma Disk.cutB (h : Disk r) (d j : ℤ) (hd : -4 ≤ d) (n : ℕ) :
    ‖cut r d j n‖ ≤ boundP r * ‖r‖^(loss j) := by
  let e := fun i : ℕ => d+20*j+20+20*(i:ℤ)
  have ht (i : ℕ) :
      ‖1-r^(e i)‖ ≤ (1+‖r‖^|e i|)*‖r‖^(min 0 (e i)) := by
    apply (norm_sub_le ..).trans
    rw [norm_one,norm_zpow]
    rcases le_total 0 (e i) with hi|hi
    · rw [abs_of_nonneg hi,min_eq_left hi,zpow_zero,mul_one]
    rw [abs_of_nonpos hi,min_eq_right hi,add_mul,one_mul,← zpow_add₀ h.pos.ne',
      neg_add_cancel,zpow_zero,add_comm]
  have he : cut r d j n = ∏ i ∈ Finset.range n, (1-r^(e i)) := by
    unfold cut qPoch
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast (r^20) i,zp,← zpow_add₀ h.nz]
    norm_num [e]
  rw [he,norm_prod]
  apply (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ht i)).trans
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun i _ => by positivity) (Real.exp_pos _).le
  · apply (Real.prod_one_add_le_exp_sum _ (fun i => by positivity : ∀ i, 0 ≤ ‖r‖^|e i|)).trans
    apply Real.exp_le_exp.mpr
    have inj : Function.Injective e := by intro a b hab; unfold e at hab; omega
    rw [← Finset.sum_image (f := fun i : ℤ => ‖r‖^|i|) inj.injOn]
    exact h.geo.sum_le_tsum _ (fun i _ => by positivity)
  · have ht' (m : ℕ) : ∏ i ∈ Finset.range m, ‖r‖^(min 0 (e i)) ≤
        ‖r‖^(loss j - loss (j+m)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ]
        apply (mul_le_mul_of_nonneg_right ih (by positivity)).trans
        rw [← zpow_add₀ h.pos.ne']
        apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
        unfold loss e
        push_cast
        rcases le_or_gt 0 (j+(m:ℤ)) with h1|h1
        · rw [min_eq_left h1,min_eq_left (by omega : 0 ≤ j+((m:ℤ)+1)),
            min_eq_left (by omega : 0 ≤ d+20*j+20+20*(m:ℤ))]
          simp
        rw [min_eq_right h1.le,min_eq_right (by omega : j+((m:ℤ)+1) ≤ 0)]
        rcases min_choice 0 (d+20*j+20+20*(m:ℤ)) with u|u <;> rw [u] <;> nlinarith
    apply (ht' n).trans
    apply zpow_le_zpow_right_of_le_one₀ h.pos h.lt.le
    unfold loss
    nlinarith [sq_nonneg (min 0 (j+(n:ℤ)))]

private lemma Disk.wdom (h : Disk r) (d k : ℤ) (hd : |d| ≤ 4) :
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ n j, ‖wN r d n k j‖ ≤ b j := by
  refine ⟨_,(h.gauss 10 (2*d-10+20*k) (d*k) (by decide)).mul_right (boundP r * boundP r),
    fun n j => ?_⟩
  have hb : 0 < boundP r := Real.exp_pos _
  rw [abs_le] at hd
  rw [wN,mul_assoc,norm_mul,norm_mul,w,norm_zpow]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (h.cutB d j (by omega) n) (h.cutB (-d) (-j) (by omega) n)
      (norm_nonneg _) (by positivity)) (by positivity)).trans
  rw [mul_mul_mul_comm (boundP r),mul_comm (boundP r*_),← mul_assoc,← zpow_add₀ h.pos.ne',
    ← zpow_add₀ h.pos.ne']
  apply le_of_eq
  unfold loss
  rcases le_total j 0 with hj|hj
  · rw [min_eq_right hj,min_eq_left (by omega : 0 ≤ -j)]; ring_nf
  rw [min_eq_left hj,min_eq_right (by omega : -j ≤ 0)]; ring_nf

private lemma Disk.ws (h : Disk r) {d : ℤ} (hd : |d| ≤ 4) (n : ℕ) (k : ℤ) :
    Summable (wN r d n k) := by
  obtain ⟨_,h1,h2⟩ := h.wdom d k hd
  exact h1.of_norm_bounded (h2 n)

private lemma Disk.ylim (h : Disk r) {d : ℤ} (hd : |d| ≤ 4) :
    Tendsto (fun n => Y r d n 0) atTop (𝓝 (Yinf r d)) := by
  obtain ⟨_,hb,hb'⟩ := h.wdom d 0 hd
  obtain ⟨_,hc,hc'⟩ := h.wdom d 1 hd
  have g := h.pow (m:=20) (by decide)
  unfold Y Yinf
  simp_rw [sub_zero,← (h.ws hd _ 0).tsum_add (h.ws hd _ 1)]
  refine tendsto_tsum_of_dominated_convergence (hb.add hc) (fun j => ?_)
    (Eventually.of_forall fun n j => (norm_add_le ..).trans (add_le_add (hb' n j) (hc' n j)))
  simp only [wN,cut,capP,← add_mul]
  exact ((g.plim _).const_mul _).mul (g.plim _)

private lemma Disk.ystep (h : Disk r) {d : ℤ} (hd : |d| ≤ 4) (n : ℕ) (k : ℤ) :
    Y r d (n+1) k = (1+((r^20)^(n+1))^2)*Y r d n k -
      (r^20)^(n+1)*(Y r d n (k+1)+Y r d n (k-1)) := by
  let t := (r^20)^(n+1)
  have e (i : ℤ) : (∑' j, wN r d (n+1) i j) = (1+t^2)*(∑' j, wN r d n i j) -
      t*((∑' j, wN r d n (i+1) j)+(∑' j, wN r d n (i-1) j)) := by
    rw [← (h.ws hd ..).tsum_add (h.ws hd ..),← tsum_mul_left,← tsum_mul_left,
      ← ((h.ws hd ..).mul_left _).tsum_sub (((h.ws hd ..).add (h.ws hd ..)).mul_left _)]
    apply tsum_congr
    intro j
    have hc (a b : ℤ) : cut r a b (n+1) = cut r a b n*(1-t*r^(a+20*b)) := by
      unfold cut t
      rw [ps,zpow_add₀ h.nz _ 20,pow_succ,show r^(20:ℤ)=r^20 by norm_num]
      ring
    have hp : w r d (i+1) j = w r d i j*r^(d+20*j) := by
      unfold w; rw [← zpow_add₀ h.nz]; ring_nf
    have hm : w r d (i-1) j = w r d i j*r^(-d+20*(-j)) := by
      unfold w; rw [← zpow_add₀ h.nz]; ring_nf
    have hin : r^(d+20*j)*r^(-d+20*(-j)) = 1 := by
      rw [← zpow_add₀ h.nz,show d+20*j+(-d+20*(-j))=0 by ring,zpow_zero]
    simp only [wN,hc,hp,hm]
    linear_combination t^2*w r d i j*cut r d j n*cut r (-d) (-j) n*hin
  unfold Y
  rw [e,e,show 1-(k+1) = 1-k-1 by ring,show 1-(k-1) = 1-k+1 by ring]
  unfold t
  ring

private lemma ybase (r : ℂ) (d k : ℤ) : Y r d 0 k =
    (∑' j, w r d k j) + ∑' j, w r d (1-k) j := by simp [Y,wN,cut,qPoch]

private lemma Disk.yshift (h : Disk r) (d k : ℤ) :
    Y r d 0 (k+2) = r^(-10-20*k)*Y r d 0 k := by
  have e (i : ℤ) : (∑' j, w r d (i+2) j) = r^(-10-20*i)*(∑' j, w r d i j) := by
    rw [← tsum_mul_left]
    conv_rhs => rw [← (Equiv.addRight (1:ℤ)).tsum_eq]
    apply tsum_congr
    intro j
    simp only [w,Equiv.coe_addRight,← zpow_add₀ h.nz]
    ring_nf
  rw [ybase,ybase,mul_add,e]
  congr 1
  rw [show 1-k=1-(k+2)+2 by ring,e,← mul_assoc,← zpow_add₀ h.nz,
    show -10-20*k+(-10-20*(1-(k+2)))=0 by ring,zpow_zero,one_mul]

private lemma Disk.yprop (h : Disk r) :
    Yinf r 4 * Y r 0 0 0 = Yinf r 0 * Y r 4 0 0 := by
  have e (n : ℕ) (k : ℤ) : Y r 4 n k * Y r 0 0 0 = Y r 0 n k * Y r 4 0 0 := by
    induction n generalizing k with
    | zero =>
      let ok := fun i => Y r 4 0 i * Y r 0 0 0 = Y r 0 0 i * Y r 4 0 0
      have step (i : ℤ) : ok (i+2) ↔ ok i := by
        unfold ok
        rw [h.yshift,h.yshift,mul_assoc,mul_assoc,mul_right_inj' (zpow_ne_zero _ h.nz)]
      have ev (m : ℤ) : ok (2*m) := by
        induction m using Int.induction_on with
        | zero => simp [ok,mul_comm]
        | succ n ih => rw [mul_add,mul_one]; exact (step _).mpr ih
        | pred n ih => apply (step _).mp; rw [show 2*(-(n:ℤ)-1)+2=2*(-(n:ℤ)) by ring]; exact ih
      obtain ⟨m,hm|hm⟩ := Int.even_or_odd' k
      · rw [hm]; exact ev m
      have u (d) : Y r d 0 k = Y r d 0 (2*(-m)) := by
        rw [ybase,ybase,show 1-k=2*(-m) by omega,show 1-2*(-m)=k by omega,add_comm]
      rw [u,u 0]
      exact ev _
    | succ n ih =>
      rw [h.ystep (by decide : |(4:ℤ)| ≤ 4),h.ystep (by decide : |(0:ℤ)| ≤ 4)]
      linear_combination (1+((r^20)^(n+1))^2)*ih k -
        (r^20)^(n+1)*(ih (k+1)+ih (k-1))
  exact tendsto_nhds_unique ((h.ylim (by decide : |(4:ℤ)| ≤ 4)).mul_const _)
    (((h.ylim (by decide : |(0:ℤ)| ≤ 4)).mul_const _).congr'
      (Eventually.of_forall fun n => (e n 0).symm))

private lemma Disk.first (h : Disk q) (a : ℂ) :
    P a q = (1-a)*P (a*q) q := by
  unfold P
  have ht : Multipliable (fun n : ℕ => 1-a*q^(n+1)) := by
    simpa only [pow_succ',mul_assoc] using h.pm (a*q)
  rw [tprod_eq_zero_mul' (f := fun i : ℕ => 1-a*q^i) ht]
  simp only [pow_zero,mul_one,pow_succ',mul_assoc]

private def Z (r : ℂ) (d j : ℤ) :=
  (1-r^(d+20*j))*capP r d j * capP r (-d) (-j)

private lemma Disk.zprod (h : Disk r) (d j : ℤ) :
    Z r d j = sg j*r^(-10*j^2+(10-d)*j)*Z r d 0 := by
  have f (t : ℤ) : P (r^t) (r^20) = (1-r^t)*P (r^(t+20)) (r^20) := by
    rw [(h.pow (by decide)).first,zpow_add₀ h.nz]
    norm_num
  have s (i : ℤ) : Z r d (i+1) = -r^(-(d+20*i))*Z r d i := by
    unfold Z capP
    rw [← f,show d+20*(i+1)=d+20*i+20 by ring,show -d+20*(-(i+1))+20 = -(d+20*i) by ring,
      f (-(d+20*i)), show -(d+20*i)+20 = -d+20*(-i)+20 by ring,zpow_neg]
    have := zpow_ne_zero (d+20*i) h.nz
    field_simp
    ring
  let g := fun i : ℤ => sg i*r^(-10*i^2+(10-d)*i)*Z r d 0
  have e (i) : g (i+1) = -r^(-(d+20*i))*g i := by
    unfold g
    rw [sg_s,neg_mul (sg i),neg_mul (_*_ : ℂ),neg_mul (r^(_ : ℤ)),
      ← mul_assoc (r^(_ : ℤ)),mul_left_comm _ (sg i),← zpow_add₀ h.nz]
    ring_nf
  change Z r d j = g j
  induction j using Int.induction_on with
  | zero => simp [g,sg]
  | succ n ih => rw [s,e,ih]
  | pred n ih =>
    apply mul_left_cancel₀ (neg_ne_zero.mpr (zpow_ne_zero (-(d+20*(-(n:ℤ)-1))) h.nz))
    rw [← s,← e,sub_add_cancel,ih]

private lemma Disk.y0 (h : Disk r) : Yinf r 0 = 2*J (r^20)^2 := by
  have hz : Z r 0 0 = 0 := by simp [Z]
  unfold Yinf
  rw [tsum_eq_single 0]
  · norm_num [w,capP,J]
    ring
  intro j hj
  have e := h.zprod 0 j
  rw [hz,mul_zero] at e
  have hn : 1-r^((0:ℤ)+20*j) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    have h1 := congrArg norm eq
    rw [norm_one,norm_zpow] at h1
    have hh := (zpow_right_strictAnti₀ h.pos h.lt).injective
      (show ‖r‖^((0:ℤ)+20*j) = ‖r‖^(0:ℤ) by rw [zpow_zero,h1])
    omega
  rw [Z,mul_assoc] at e
  rw [mul_assoc,(mul_eq_zero.mp e).resolve_left hn,mul_zero]

private def divP (r : ℂ) := P (r^4) (r^20)*P (r^16) (r^20)

private lemma Disk.y4 (h : Disk r) : Yinf r 4 = divP r * ∑' j, Ls r j := by
  have hz : Z r 4 0 = divP r := by
    unfold Z capP divP
    rw [(h.pow (by decide)).first (r^4),← pow_add]
    norm_num
  unfold Yinf
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  have v : w r 4 1 j = w r 4 0 j*z r j := by
    rw [w,w,z,← zpow_add₀ h.nz]
    ring_nf
  have u : w r 4 0 j * Z r 4 j = Nw r j * divP r := by
    rw [h.zprod,hz,Nw,Gs,w,← mul_assoc,mul_left_comm _ (sg j),← zpow_add₀ h.nz]
    ring_nf
  change w r 4 0 j * ((1-z r j)*capP r 4 j*capP r (-4) (-j)) = _ at u
  obtain ⟨_,_,hb⟩ := h.zb
  have hn := (hb j).1
  rw [v,Ls,Lw]
  apply mul_left_cancel₀ hn
  rw [mul_left_comm (1-z r j) (divP r),mul_sub,mul_left_comm _ 2,mul_div_cancel₀ _ hn]
  linear_combination (1+z r j)*u

private lemma Disk.yfinite (h : Disk r) (d : ℤ) :
    Y r d 0 0 = ∑' j, Gu r 5 (d-5) j := by
  let e : ℤ ⊕ ℤ → ℤ := Sum.elim (fun j => 2*j) (fun j => 2*j+1)
  have hi : Function.Bijective e := by
    constructor
    · rintro (a|a) (b|b) he <;> simp [e] at he ⊢ <;> omega
    intro j
    obtain ⟨m,hm|hm⟩ := Int.even_or_odd' j
    · exact ⟨Sum.inl m,hm.symm⟩
    exact ⟨Sum.inr m,hm.symm⟩
  let g := Gu r 5 (d-5) ∘ e
  have hs : Summable g := (h.gu 5 (d-5) (by decide)).comp_injective hi.1
  have l : (∑' j, Gu r 5 (d-5) j) = ∑' p, g p := ((Equiv.ofBijective e hi).tsum_eq _).symm
  rw [l,Summable.tsum_sum (hs.comp_injective Sum.inl_injective)
    (hs.comp_injective Sum.inr_injective),ybase]
  congr 1 <;> apply tsum_congr <;> intro j <;> simp only [w,g,Gu,Function.comp_apply,e,
    Sum.elim_inl,Sum.elim_inr] <;> ring_nf

private lemma Disk.pmSquare (h : Disk q) (a : ℂ) :
    P a q * P (-a) q = P (a^2) (q^2) := by
  unfold P
  rw [← (h.pm a).tprod_mul (h.pm (-a))]
  apply tprod_congr
  intro n
  ring

private lemma Disk.lambert (h : Disk r) :
    divP r * (∑' j, Ls r j) = J (r^10) * ∑' k, T r k := by
  have g := h.pow (m:=10) (by decide)
  have e : Y r 4 0 0 = ∑' k, T r k := by
    rw [h.yfinite]
    conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
    apply tsum_congr
    intro j
    simp only [Equiv.neg_apply,T,Gu]
    ring_nf
  have p : J (r^10)*Y r 0 0 0 = 2*J (r^20)^2 := by
    have f : Y r 0 0 0 = J (r^10)*P (-1) (r^10)*P (-(r^10)) (r^10) := by
      rw [h.yfinite]
      simpa using h.tu 5 0 10 (by decide) (by decide)
    rw [f,g.first (-1),neg_one_mul]
    have v := g.pmSquare (r^10)
    rw [← pow_mul] at v
    change J (r^10)*P (-(r^10)) (r^10) = J (r^20) at v
    rw [← v]
    ring
  have t := h.yprop
  rw [h.y0,h.y4,e] at t
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0)
    (pow_ne_zero 2 (h.pow (m:=20) (by decide)).jnz))
  linear_combination J (r^10)*t - (divP r*(∑' j, Ls r j))*p

private lemma Disk.splitFive (h : Disk r) :
    J (r^2) = J (r^10)*P (r^2) (r^10)*P (r^4) (r^10)*P (r^6) (r^10)*P (r^8) (r^10) := by
  have g := h.pow (m:=10) (by decide)
  have e (n : ℕ) : qPoch (r^2) (r^2) (5*n) = qPoch (r^10) (r^10) n *
      qPoch (r^2) (r^10) n * qPoch (r^4) (r^10) n * qPoch (r^6) (r^10) n *
      qPoch (r^8) (r^10) n := by
    induction n with
    | zero => simp [qPoch]
    | succ n ih =>
      rw [Nat.mul_succ,show 5*n+5 = 5*n+1+1+1+1+1 by omega]
      simp only [ps,ih]
      ring
  have ht : Tendsto (fun n : ℕ => 5*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 5*n; omega) tendsto_id
  exact tendsto_nhds_unique (((h.pow (m:=2) (by decide)).plim (r^2)).comp ht)
    (((((g.plim (r^10)).mul (g.plim (r^2))).mul (g.plim (r^4))).mul
      (g.plim (r^6)) |>.mul (g.plim (r^8))).congr' (Eventually.of_forall fun n => (e n).symm))

private lemma Disk.theta (h : Disk r) :
    thetaPhi (-(r^10))*J (r^20) = J (r^10)^2 := by
  have a : thetaPhi (-(r^10)) = ∑' j, Gs r 10 0 j := by
    unfold thetaPhi
    apply tsum_congr
    intro j
    rw [neg_pow,← zpow_natCast (-1:ℂ),← zpow_natCast (r^10),Nat.cast_pow,Int.natCast_natAbs,
      sq_abs,zp,Gs,zero_mul,add_zero,sg]
    congr 1
    rw [sq,← Int.cast_negOnePow,Int.negOnePow_mul_self,Int.cast_negOnePow]
  have b : J (r^10) = P (r^10) (r^20)*J (r^20) := by
    have s (n : ℕ) : qPoch (r^10) (r^10) (2*n) =
        qPoch (r^10) (r^20) n * qPoch (r^20) (r^20) n := by
      induction n with
      | zero => simp [qPoch]
      | succ n ih =>
        rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,ps,ps,ih,ps,ps]
        ring
    have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
    have g := h.pow (m:=20) (by decide)
    exact tendsto_nhds_unique (((h.pow (m:=10) (by decide)).plim (r^10)).comp ht)
      (((g.plim (r^10)).mul (g.plim (r^20))).congr' (Eventually.of_forall fun n => (s n).symm))
  have c : ∑' j, Gs r 10 0 j = J (r^20)*P (r^10) (r^20)*P (r^10) (r^20) := by
    simpa using h.ts 10 10 10 (by decide) (by decide)
  rw [a,b,c]
  ring

private lemma Disk.product (h : Disk r) :
    J (r^20) * divP r * (thetaPhi (-(r^10))*rrG (r^2)) = (∑' j, V r j)*J (r^10) := by
  have v : ∑' j, V r j = J (r^10)*P (-(r^2)) (r^10)*P (-(r^8)) (r^10) := by
    simpa [V] using h.tu 5 2 8 (by decide) (by decide)
  have u : J (r^2)*rrG (r^2) = J (r^10)*P (r^6) (r^10)*P (r^4) (r^10) := by
    rw [h.rogers]
    simpa using h.ts 5 6 4 (by decide) (by decide)
  have g := h.pow (m:=10) (by decide)
  have s (a : ℕ) : P (r^(a*2)) (r^20) = P (r^a) (r^10)*P (-(r^a)) (r^10) := by
    rw [g.pmSquare,← pow_mul,← pow_mul]
  apply mul_left_cancel₀ (h.pow (m:=2) (by decide)).jnz
  calc
    _ = divP r * (thetaPhi (-(r^10))*J (r^20)) * (J (r^2)*rrG (r^2)) := by ring
    _ = _ := by rw [h.theta,u,h.splitFive,v,divP, s 2, s 8]; ring

private lemma Disk.identity (h : Disk r) :
    mockF0 (r^2)+2*mtcPhi ((r^2)^2) = thetaPhi (-(r^10))*rrG (r^2) := by
  have g := h.pow (m:=10) (by decide)
  have t : ∑' j, T r j = J (r^10)*P (-(r^6)) (r^10)*P (-(r^4)) (r^10) := by
    simpa [T] using h.tu 5 6 4 (by decide) (by decide)
  have nt : (∑' j, T r j) ≠ 0 := by
    rw [t]
    exact mul_ne_zero (mul_ne_zero g.jnz (g.pnz (by rw [norm_neg]; exact (h.pow (by decide)).lt)))
      (g.pnz (by rw [norm_neg]; exact (h.pow (by decide)).lt))
  have p := h.pow (m:=20) (by decide)
  have nd : divP r ≠ 0 := mul_ne_zero (p.pnz (h.pow (by decide)).lt) (p.pnz (h.pow (by decide)).lt)
  apply mul_left_cancel₀ (mul_ne_zero p.jnz nd)
  apply mul_right_cancel₀ nt
  rw [h.product]
  linear_combination -divP r*h.combine + (∑' j, V r j)*h.lambert

theorem solution(q : ℂ) (hq : ‖q‖ < 1) :
    mockF0 q + 2 * mtcPhi (q ^ 2) - thetaPhi (-(q ^ 5)) * rrG q = 0 := by
  by_cases hz : q = 0
  · subst q
    have f : mockF0 0 = 1 := by
      unfold mockF0
      rw [tsum_eq_single 0]
      · simp [qPoch]
      exact fun n hn => by rw [zero_pow (pow_ne_zero 2 hn),zero_div]
    have m : mtcPhi 0 = 0 := by
      unfold mtcPhi
      rw [tsum_eq_single 0]
      · simp [qPoch]
      exact fun n hn => by rw [zero_pow (mul_ne_zero (by decide) (pow_ne_zero 2 hn)),zero_div]
    have t : thetaPhi 0 = 1 := by
      unfold thetaPhi
      rw [tsum_eq_single 0]
      · simp
      exact fun n hn => zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn))
    have g : rrG 0 = 1 := by
      unfold rrG
      rw [tsum_eq_single 0]
      · simp [qPoch]
      exact fun n hn => by rw [zero_pow (pow_ne_zero 2 hn),zero_div]
    norm_num [f,m,t,g]
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq q (by decide : 0 < 2)
  subst q
  rw [norm_pow] at hq
  have h : Disk r := ⟨fun e => hz (by simp [e]),lt_of_not_ge fun e => hq.not_ge (one_le_pow₀ e)⟩
  rw [← pow_mul r 2 5,sub_eq_zero]
  exact h.identity