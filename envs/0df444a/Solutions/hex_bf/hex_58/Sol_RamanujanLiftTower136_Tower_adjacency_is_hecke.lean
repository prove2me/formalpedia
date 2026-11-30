-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.adjacency_is_hecke
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:05:42.121269+00:00
-- url     : https://prove2.me/submissions/ad77145c-cbc2-4bf5-a1df-d088d8a80b50
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8d.hex_e2.Def_RLT136_LibD
import Theorems.hex_7d.hex_7b.Thm_RamanujanLiftTower136_Tower_level_zero_units
import Theorems.hex_c7.hex_ee.Thm_RamanujanLiftTower136_Tower_level_zero_class_number_one
import Theorems.hex_16.hex_5b.Thm_RamanujanLiftTower136_Tower_prime_neighbor_count
import Theorems.hex_fd.hex_04.Thm_RamanujanLiftTower136_Tower_adjacency_hecke_equation


namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma exists_root (p : ℕ) (hp : admissible p) : ∃ s : ℕ, s < p ∧ (((s : ℤ))^2 - s - 4) % (p : ℤ) = 0 := by
  obtain ⟨hpr, hp17⟩ := hp
  have := Fact.mk hpr
  have hp2 : p ≠ 2 := by intro h; subst h; norm_num at hp17
  have h17 : IsSquare ((17 : ℕ) : ZMod p) := by
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 17) (q := p) (by norm_num) hp2]
    have : ((p : ℕ) : ZMod 17) = 1 := by
      rw [← ZMod.natCast_mod, hp17]; simp
    rw [this]; exact ⟨1, by simp⟩
  obtain ⟨t, ht⟩ := h17
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hpr.two_le
    interval_cases p <;> simp_all
  set s0 : ZMod p := (1 + t) / 2
  have hs0 : s0^2 - s0 - 4 = 0 := by
    simp only [s0]; field_simp; push_cast at ht; linear_combination -ht
  refine ⟨s0.val, ZMod.val_lt s0, ?_⟩
  apply Int.emod_eq_zero_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rw [ZMod.natCast_zmod_val]; exact hs0

lemma smallerRoot_spec (p : ℕ) (hp : admissible p) :
    smallerRoot p < p ∧ (((smallerRoot p : ℤ))^2 - smallerRoot p - 4) % (p : ℤ) = 0 := by
  obtain ⟨s, hs, hroot⟩ := exists_root p hp
  set S := (Finset.range p).filter (fun (s : ℕ) => ((s : ℤ)^2 - (s : ℤ) - 4) % (p : ℤ) = 0)
  have hne : S.Nonempty := ⟨s, by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hs, hroot⟩⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have hmS : m ∈ S := Finset.mem_of_min hm
  have : smallerRoot p = m := by
    unfold smallerRoot; rw [show ((Finset.range p).filter _).min = (m : WithTop ℕ) from hm]; rfl
  rw [this]; simp only [S, Finset.mem_filter, Finset.mem_range] at hmS; exact hmS

lemma root_zmod (p : ℕ) (hp : admissible p) :
    ((smallerRoot p : ZMod p))^2 - (smallerRoot p : ZMod p) - 4 = 0 := by
  have h := (smallerRoot_spec p hp).2
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.dvd_of_emod_eq_zero h)
  push_cast at this; exact this

noncomputable def redP (p : ℕ) (hp : admissible p) : OF →+* ZMod p :=
  toZMod p (smallerRoot p) (root_zmod p hp)

lemma coe_natOF (n : ℕ) : ((n : OF) : F) = (n : F) := by push_cast; rfl

lemma p_mem_P (p : ℕ) : (p : OF) ∈ P p :=
  Ideal.subset_span (Or.inl (by simp))

lemma omega_sub_mem_P (p : ℕ) : omegaO - (smallerRoot p : OF) ∈ P p :=
  Ideal.subset_span (Or.inr (by
    rw [map_sub, map_natCast]; rfl))

lemma cu_nat (n : ℕ) : cu (n : OF) = n ∧ cv (n : OF) = 0 := by
  apply coords_eq; rw [coe_natOF]; ext <;> simp

lemma cu_omega_sub (s : ℕ) : cu (omegaO - (s : OF)) = -s ∧ cv (omegaO - (s : OF)) = 1 := by
  apply coords_eq
  rw [show ((omegaO - (s : OF) : OF) : F) = (omegaO : F) - ((s : OF) : F) from rfl, coe_natOF, coe_omegaO]
  ext <;> simp; ring

lemma P_le_ker (p : ℕ) (hp : admissible p) : P p ≤ RingHom.ker (redP p hp) := by
  unfold P; rw [Ideal.span_le]
  rintro x (hx | hx)
  · have : x = (p : OF) := by
      apply NumberField.RingOfIntegers.ext; rw [coe_natOF]; exact hx
    subst this
    show toZMod p _ _ (p : OF) = 0
    rw [toZMod_apply, (cu_nat p).1, (cu_nat p).2]; simp
  · have : x = omegaO - (smallerRoot p : OF) := by
      apply NumberField.RingOfIntegers.ext
      rw [show ((omegaO - (smallerRoot p : OF) : OF) : F) = (omegaO : F) - ((smallerRoot p : OF) : F) from rfl,
        coe_natOF]; exact hx
    subst this
    show toZMod p _ _ _ = 0
    rw [toZMod_apply, (cu_omega_sub _).1, (cu_omega_sub _).2]; simp

lemma mem_P_of (p : ℕ) (hp : admissible p) (x : OF) (hx : redP p hp x = 0) : x ∈ P p := by
  have hx' : ((cu x + cv x * smallerRoot p : ℤ) : ZMod p) = 0 := by
    push_cast; exact hx
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hx'
  have e : x = (k : OF) * (p : OF) + (cv x : OF) * (omegaO - (smallerRoot p : OF)) := by
    conv_lhs => rw [OF_eq_lin x]
    have : (cu x : OF) = (p : OF) * k - (cv x : OF) * (smallerRoot p : OF) := by
      have : cu x = p * k - cv x * smallerRoot p := by linarith
      rw [this]; push_cast; ring
    rw [this]; ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (p_mem_P p)) (Ideal.mul_mem_left _ _ (omega_sub_mem_P p))

lemma one_not_mem_P (p : ℕ) (hp : admissible p) : (1 : OF) ∉ P p := by
  intro h
  have := P_le_ker p hp h
  rw [RingHom.mem_ker, map_one] at this
  have : Fact (1 < p) := ⟨hp.1.one_lt⟩
  exact one_ne_zero (by assumption : (1 : ZMod p) = 0)

lemma P_ne_bot (p : ℕ) (hp : admissible p) : P p ≠ ⊥ := by
  intro h
  have := p_mem_P p
  rw [h, Ideal.mem_bot] at this
  have h0 : ((p : OF) : F) = 0 := by rw [this]; rfl
  rw [coe_natOF] at h0
  have : (p : F) ≠ 0 := by exact_mod_cast hp.1.ne_zero
  exact this h0

noncomputable def Nz (z : OF) : ℤ := (cu z)^2 + cu z * cv z - 4 * (cv z)^2

lemma Nz_cast (z : OF) : ((Nz z : ℤ) : ℚ) = QuadraticAlgebra.norm (z : F) := by
  rw [norm_coords, Nz]; push_cast; ring

lemma Nz_mul (z w : OF) : Nz (z * w) = Nz z * Nz w := by
  have : ((Nz (z * w) : ℤ) : ℚ) = ((Nz z * Nz w : ℤ) : ℚ) := by
    push_cast; rw [Nz_cast, Nz_cast, Nz_cast, show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, map_mul]
  exact_mod_cast this

lemma tp_assoc (y : OF) (hy0 : y ≠ 0) : ∃ u : OF, IsUnit u ∧ totallyPositive ((u * y : OF) : F) := by
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  have hN : tauPlus (y : F) * tauMinus (y : F) ≠ 0 := by
    rw [tau_prod]; exact_mod_cast norm_ne_zero' _ hyF
  have hp : tauPlus (y : F) ≠ 0 := left_ne_zero_of_mul hN
  have hm : tauMinus (y : F) ≠ 0 := right_ne_zero_of_mul hN
  have hs := four_lt_sqrt17
  have cm : ∀ u : OF, ((u * y : OF) : F) = (u : F) * (y : F) := fun u => rfl
  rcases hp.lt_or_gt with hp | hp <;> rcases hm.lt_or_gt with hm | hm
  · refine ⟨-1, isUnit_one.neg, ?_⟩
    have e : ((-1 : OF) : F) = ⟨-1, 0⟩ := by push_cast; ext <;> simp
    rw [cm, e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨-epsO, epsO_unit.neg, ?_⟩
    have e : ((-epsO : OF) : F) = ⟨-4, -1⟩ := by push_cast [coe_epsO]; ext <;> simp
    rw [cm, e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨epsO, epsO_unit, ?_⟩
    rw [cm, coe_epsO]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨1, isUnit_one, ?_⟩
    rw [one_mul]; exact ⟨hp, hm⟩

lemma tp_norm_pos (z : OF) (hz : totallyPositive (z : F)) : 0 < Nz z := by
  have h := tau_prod (z : F)
  rw [← Nz_cast] at h
  have : (0 : ℝ) < ((Nz z : ℚ) : ℝ) := by rw [← h]; exact mul_pos hz.1 hz.2
  exact_mod_cast this

lemma isUnit_of_Nz_one (z : OF) (h : Nz z = 1) : IsUnit z := by
  apply isUnit_of_norm; left; rw [← Nz_cast, h]; simp

lemma prime_gen (p : ℕ) (hp : admissible p) :
    ∃ π : OF, totallyPositive (π : F) ∧ P p = Ideal.span {π} ∧ Nz π = p := by
  obtain ⟨y, hy0, hy⟩ := principal_of_ne_bot (P p) (P_ne_bot p hp)
  obtain ⟨u, hu, htp⟩ := tp_assoc y hy0
  refine ⟨u * y, htp, by rw [hy, Ideal.span_singleton_mul_left_unit hu], ?_⟩
  set π := u * y
  have hPπ : P p = Ideal.span {π} := by rw [hy, Ideal.span_singleton_mul_left_unit hu]
  have hpos := tp_norm_pos π htp
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.1 (hPπ ▸ p_mem_P p)
  have hNp : Nz γ * Nz π = (p : ℤ)^2 := by
    rw [← Nz_mul, hγ]; unfold Nz; rw [(cu_nat p).1, (cu_nat p).2]; ring
  have hγpos : 0 < Nz γ := by
    by_contra hneg; push Not at hneg
    have : Nz γ * Nz π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpos.le
    nlinarith [hp.1.pos]
  have hdvd : (Nz π).natAbs ∣ p^2 := by
    have : (Nz π) ∣ (p : ℤ)^2 := ⟨Nz γ, by rw [← hNp]; ring⟩
    have := Int.natAbs_dvd_natAbs.2 this
    simpa using this
  obtain ⟨i, hi, hieq⟩ := (Nat.dvd_prime_pow hp.1).1 hdvd
  have hNπ : Nz π = (p : ℤ)^i := by
    have : ((Nz π).natAbs : ℤ) = Nz π := Int.natAbs_of_nonneg hpos.le
    rw [← this, hieq]; push_cast; ring
  interval_cases i
  · exfalso
    apply one_not_mem_P p hp
    rw [hPπ, Ideal.span_singleton_eq_top.2 (isUnit_of_Nz_one π (by simpa using hNπ))]; trivial
  · simpa using hNπ
  · exfalso
    have hγ1 : Nz γ = 1 := by
      have hp0 : (p : ℤ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.1.ne_zero)
      rw [hNπ] at hNp
      have := mul_right_cancel₀ hp0 (hNp.trans (one_mul _).symm)
      exact this
    have hγu := isUnit_of_Nz_one γ hγ1

    have hPp : P p = Ideal.span {(p : OF)} := by
      rw [hPπ, ← hγ, Ideal.span_singleton_mul_left_unit hγu]
    have hm := omega_sub_mem_P p
    rw [hPp, Ideal.mem_span_singleton'] at hm
    obtain ⟨δ, hδ⟩ := hm
    have h1 := (cu_mul δ (p : OF)).2
    rw [hδ, (cu_omega_sub _).2, (cu_nat p).1, (cu_nat p).2] at h1
    have : (p : ℤ) ∣ 1 := ⟨cv δ, by linarith⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    have := hp.1.one_lt
    omega

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma coe_mulOF (a b : OF) : ((a * b : OF) : F) = (a : F) * (b : F) := rfl

lemma epsO_mul_inv : epsO * epsInv = 1 := by
  apply NumberField.RingOfIntegers.ext
  rw [show ((epsO * epsInv : OF) : F) = (epsO : F) * (epsInv : F) from rfl, coe_epsO, coe_epsInv]
  ext <;> simp <;> norm_num

noncomputable def epsU : OFˣ :=
  ⟨epsO * epsO, epsInv * epsInv,
    by rw [show epsO * epsO * (epsInv * epsInv) = (epsO * epsInv) * (epsO * epsInv) by ring, epsO_mul_inv, one_mul],
    by rw [show epsInv * epsInv * (epsO * epsO) = (epsO * epsInv) * (epsO * epsInv) by ring, epsO_mul_inv, one_mul]⟩

noncomputable def EE : ℝ := 33 + 8 * Real.sqrt 17
noncomputable def EE' : ℝ := 33 - 8 * Real.sqrt 17

lemma EE_mul : EE * EE' = 1 := by
  unfold EE EE'; nlinarith [sqrt17_sq]
lemma EE_pos : 0 < EE := by unfold EE; positivity
lemma EE'_pos : 0 < EE' := by
  have := EE_mul; have := EE_pos; nlinarith
lemma EE'_eq : EE' = EE⁻¹ := by
  exact eq_inv_of_mul_eq_one_right EE_mul

lemma tau_epsU : tauPlus ((epsU : OF) : F) = EE ∧ tauMinus ((epsU : OF) : F) = EE' := by
  show tauPlus ((epsO * epsO : OF) : F) = EE ∧ tauMinus ((epsO * epsO : OF) : F) = EE'
  rw [show ((epsO * epsO : OF) : F) = (epsO : F) * (epsO : F) from rfl, tauPlus_mul, tauMinus_mul,
    coe_epsO, (tau_mk _ _).1, (tau_mk _ _).2]
  unfold EE EE'; push_cast; constructor <;> nlinarith [sqrt17_sq]

lemma tau_epsU_inv : tauPlus (((epsU⁻¹ : OFˣ) : OF) : F) = EE' ∧ tauMinus (((epsU⁻¹ : OFˣ) : OF) : F) = EE := by
  show tauPlus ((epsInv * epsInv : OF) : F) = EE' ∧ tauMinus ((epsInv * epsInv : OF) : F) = EE
  rw [show ((epsInv * epsInv : OF) : F) = (epsInv : F) * (epsInv : F) from rfl, tauPlus_mul, tauMinus_mul,
    coe_epsInv, (tau_mk _ _).1, (tau_mk _ _).2]
  unfold EE EE'; push_cast; constructor <;> nlinarith [sqrt17_sq]

lemma tau_epsU_zpow (k : ℤ) : tauPlus (((epsU ^ k : OFˣ) : OF) : F) = EE ^ k ∧
    tauMinus (((epsU ^ k : OFˣ) : OF) : F) = EE ^ (-k) := by
  induction k using Int.induction_on with
  | zero => simp [tauPlus, tauMinus]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul,
      ih.1, ih.2, tau_epsU.1, tau_epsU.2, EE'_eq]
    constructor
    · rw [zpow_add_one₀ EE_pos.ne']
    · rw [show -((i : ℤ) + 1) = -(i : ℤ) - 1 by ring, zpow_sub_one₀ EE_pos.ne']
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul,
      ih.1, ih.2, tau_epsU_inv.1, tau_epsU_inv.2, EE'_eq]
    constructor
    · rw [zpow_sub_one₀ EE_pos.ne']
    · rw [show -(-(i : ℤ) - 1) = -(-(i : ℤ)) + 1 by ring, zpow_add_one₀ EE_pos.ne']

lemma one_lt_EE : 1 < EE := by unfold EE; have : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _; linarith

lemma balanced_exists (p : ℕ) (hp : admissible p) : ∃ x : OF, x ∈ P p ∧ Nz x = p ∧
    0 < tauPlus (x : F) ∧ 0 < tauMinus (x : F) ∧ EE' * p ≤ tauPlus (x : F) ^ 2 ∧
    tauPlus (x : F) ^ 2 ≤ EE * p := by
  obtain ⟨π, htp, hP, hN⟩ := prime_gen p hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hAB : tauPlus (π : F) * tauMinus (π : F) = p := by
    rw [tau_prod, ← Nz_cast, hN]; push_cast; ring
  set A0 := tauPlus (π : F)
  set B0 := tauMinus (π : F)
  have hA0 := htp.1
  have hB0 := htp.2
  set r := A0^2 * EE / p with hr
  have hrpos : 0 < r := by have := EE_pos; positivity
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hrpos (one_lt_pow₀ one_lt_EE two_ne_zero)
  set u := EE ^ n with hu
  have hupos : 0 < u := zpow_pos EE_pos n
  have e1 : (EE^2)^n = u^2 := by
    rw [hu, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have e2 : (EE^2)^(n+1) = u^2 * EE^2 := by
    rw [zpow_add_one₀ (pow_pos EE_pos 2).ne', e1]
  rw [e1] at hn1; rw [e2] at hn2
  let x : OF := ((epsU ^ (-n) : OFˣ) : OF) * π
  have hxP : x ∈ P p := Ideal.mul_mem_left _ _ (hP ▸ Ideal.mem_span_singleton_self π)
  have htx : tauPlus (x : F) = u⁻¹ * A0 ∧ tauMinus (x : F) = u * B0 := by
    rw [coe_mulOF, tauPlus_mul, tauMinus_mul, (tau_epsU_zpow (-n)).1, (tau_epsU_zpow (-n)).2,
      neg_neg, zpow_neg]
    exact ⟨rfl, rfl⟩
  refine ⟨x, hxP, ?_, ?_, ?_, ?_, ?_⟩
  · have h := tau_prod (x : F)
    rw [← Nz_cast, htx.1, htx.2] at h
    have : ((Nz x : ℚ) : ℝ) = (p : ℝ) := by
      rw [← h, ← hAB]; field_simp
    exact_mod_cast this
  · rw [htx.1]; positivity
  · rw [htx.2]; positivity
  · rw [htx.1]
    have hE := EE_mul
    have key : (u⁻¹ * A0)^2 * u^2 = A0^2 := by field_simp
    have hr' : A0^2 = r * p * EE' := by
      rw [hr]; field_simp; linear_combination (-A0^2) * hE
    have : EE' * p * u^2 ≤ (u⁻¹ * A0)^2 * u^2 := by
      rw [key, hr']; nlinarith [EE'_pos]
    exact le_of_mul_le_mul_right this (by positivity)
  · rw [htx.1]
    have hE := EE_mul
    have key : (u⁻¹ * A0)^2 * u^2 = A0^2 := by field_simp
    have hr' : A0^2 = r * p * EE' := by
      rw [hr]; field_simp; linear_combination (-A0^2) * hE
    have : (u⁻¹ * A0)^2 * u^2 ≤ EE * p * u^2 := by
      rw [key, hr']
      have : r * EE' ≤ u^2 * EE := by
        have := mul_le_mul_of_nonneg_right hn2.le EE'_pos.le
        calc r * EE' ≤ u^2 * EE^2 * EE' := this
          _ = u^2 * EE * (EE * EE') := by ring
          _ = u^2 * EE := by rw [hE, mul_one]
      nlinarith
    exact le_of_mul_le_mul_right this (by positivity)

lemma tau_coords (z : OF) : tauPlus (z : F) = (cu z + cv z / 2 : ℝ) + (cv z / 2 : ℝ) * Real.sqrt 17 ∧
    tauMinus (z : F) = (cu z + cv z / 2 : ℝ) - (cv z / 2 : ℝ) * Real.sqrt 17 := by
  rw [c_spec z, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast; exact ⟨rfl, rfl⟩

lemma redP_apply (p : ℕ) (hp : admissible p) (z : OF) :
    redP p hp z = (cu z : ZMod p) + (cv z : ZMod p) * (smallerRoot p : ZMod p) := rfl

lemma test_of_balanced (p : ℕ) (hp : admissible p) (x : OF) (hxP : x ∈ P p) (hN : Nz x = p)
    (hA : 0 < tauPlus (x : F)) (hB : 0 < tauMinus (x : F)) (h1 : EE' * p ≤ tauPlus (x : F) ^ 2)
    (h2 : tauPlus (x : F) ^ 2 ≤ EE * p) : generatorTest p (smallerRoot p) (cu x, cv x) := by
  have hAB : tauPlus (x : F) * tauMinus (x : F) = p := by
    rw [tau_prod, ← Nz_cast, hN]; push_cast; ring
  obtain ⟨tA, tB⟩ := tau_coords x
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Nz] using hN
  · have : (0 : ℝ) < 2 * cu x + cv x := by linarith
    exact_mod_cast this
  · have hsum : ((2 * cu x + cv x : ℤ) : ℝ) = tauPlus (x : F) + tauMinus (x : F) := by
      rw [tA, tB]; push_cast; ring
    have : ((2 * cu x + cv x : ℤ) : ℝ)^2 ≤ ((68 * p : ℤ) : ℝ) := by
      rw [hsum]; push_cast
      set A := tauPlus (x : F); set B := tauMinus (x : F)
      have hEsum : EE + EE' = 66 := by unfold EE EE'; ring
      have hE := EE_mul
      have q1 : (A^2 - EE * p) * (A^2 - EE' * p) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have q2 : A^2 * (A^2 + B^2 - 66 * (A * B)) ≤ 0 := by
        have : (A^2 - EE * p) * (A^2 - EE' * p) = A^4 - (EE + EE') * p * A^2 + (EE * EE') * p^2 := by ring
        rw [this, hEsum, hE, ← hAB] at q1
        nlinarith [q1]
      have q3 : A^2 + B^2 - 66 * (A * B) ≤ 0 := by
        by_contra hc; push Not at hc
        have : 0 < A^2 * (A^2 + B^2 - 66 * (A * B)) := mul_pos (by positivity) hc
        linarith
      nlinarith [q3, hAB]
    exact_mod_cast this
  · have hz : redP p hp x = 0 := P_le_ker p hp hxP
    rw [redP_apply] at hz
    have hz' : ((cu x + cv x * smallerRoot p : ℤ) : ZMod p) = 0 := by push_cast; exact hz
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz')

lemma box_of_test (p s : ℕ) (a b : ℤ) (h : generatorTest p s (a, b)) :
    a ∈ Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉) ∧
    b ∈ Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉) := by
  obtain ⟨hN, hpos, hsq, -⟩ := h
  simp only at hN hpos hsq
  set c : ℤ := ⌈Real.sqrt p⌉
  have hc : (p : ℤ) ≤ c^2 := by
    have h1 : Real.sqrt p ≤ (c : ℝ) := Int.le_ceil _
    have h2 : (p : ℝ) ≤ (c : ℝ)^2 := by
      calc (p : ℝ) = Real.sqrt p ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (c : ℝ)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    exact_mod_cast h2
  have hc0 : 0 ≤ c := Int.ceil_nonneg (Real.sqrt_nonneg _)
  have hb : b^2 ≤ (2*c)^2 := by nlinarith
  have hs : (2*a+b)^2 ≤ (9*c)^2 := by nlinarith
  have hb' := abs_le_of_sq_le_sq' hb (by linarith)
  have hs' := abs_le_of_sq_le_sq' hs (by linarith)
  simp only [Finset.mem_Icc]
  constructor <;> constructor <;> omega

lemma balancedCoordinates_spec (p : ℕ) (hp : admissible p) :
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) := by
  obtain ⟨x, hxP, hN, hA, hB, h1, h2⟩ := balanced_exists p hp
  have ht := test_of_balanced p hp x hxP hN hA hB h1 h2
  have hbox := box_of_test p (smallerRoot p) (cu x) (cv x) ht
  unfold balancedCoordinates
  simp only
  set pairs := ((Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉)).product
    (Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉))).filter (generatorTest p (smallerRoot p))
  have hmem : (cu x, cv x) ∈ pairs := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_product.2 ⟨hbox.1, hbox.2⟩, ht⟩
  have hne : pairs.toList.mergeSort pairLex ≠ [] := by
    intro h
    have : (cu x, cv x) ∈ pairs.toList.mergeSort pairLex := by
      rw [List.mem_mergeSort, Finset.mem_toList]; exact hmem
    rw [h] at this; simp at this
  obtain ⟨hd, tl, hl⟩ := List.exists_cons_of_ne_nil hne
  have hhd : hd ∈ pairs := by
    have : hd ∈ pairs.toList.mergeSort pairLex := by rw [hl]; simp
    rw [List.mem_mergeSort, Finset.mem_toList] at this; exact this
  rw [hl]; simp only [List.headD_cons]
  simp only [pairs, Finset.mem_filter] at hhd
  exact hhd.2

theorem balanced_arith (p : ℕ) (hp : admissible p) :
    totallyPositive (primeGenerator p) ∧
    principalIdeal (primeGenerator p) = idealAsModule (P p) ∧
    (∀ y ∈ ({tauPlus (primeGenerator p), tauMinus (primeGenerator p)} : Set ℝ),
      (4 + Real.sqrt 17)⁻¹ * Real.sqrt p ≤ y ∧ y ≤ (4 + Real.sqrt 17) * Real.sqrt p) ∧
    generatorTest p (smallerRoot p) (balancedCoordinates p (smallerRoot p)) := by
  have hT := balancedCoordinates_spec p hp
  set a := (balancedCoordinates p (smallerRoot p)).1
  set b := (balancedCoordinates p (smallerRoot p)).2
  have hT' : generatorTest p (smallerRoot p) (a, b) := hT
  obtain ⟨hN, hpos, hsq, hmod⟩ := hT'
  simp only at hN hpos hsq hmod
  let x : OF := (a : OF) + (b : OF) * omegaO
  have hxF : (x : F) = primeGenerator p := by
    show (((a : OF) + (b : OF) * omegaO : OF) : F) = _
    unfold primeGenerator; push_cast; rfl
  have hcx : cu x = a ∧ cv x = b := coords_eq x a b (coe_lin a b)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hAB : tauPlus (x : F) * tauMinus (x : F) = p := by
    rw [tau_prod, ← Nz_cast]
    have : Nz x = p := by unfold Nz; rw [hcx.1, hcx.2]; exact hN
    rw [this]; push_cast; ring
  obtain ⟨tA, tB⟩ := tau_coords x
  rw [hcx.1, hcx.2] at tA tB
  have hsumR : tauPlus (x : F) + tauMinus (x : F) = ((2 * a + b : ℤ) : ℝ) := by
    rw [tA, tB]; push_cast; ring
  have hsum_pos : 0 < tauPlus (x : F) + tauMinus (x : F) := by
    rw [hsumR]; exact_mod_cast hpos
  have hApos : 0 < tauPlus (x : F) := by
    by_contra h; push Not at h
    have : tauMinus (x : F) > 0 := by linarith
    nlinarith
  have hBpos : 0 < tauMinus (x : F) := by
    by_contra h; push Not at h
    nlinarith
  rw [← hxF]
  refine ⟨⟨hApos, hBpos⟩, ?_, ?_, hT⟩
  ·
    obtain ⟨π, htp, hP, hNπ⟩ := prime_gen p hp
    have hxP : x ∈ P p := by
      apply mem_P_of p hp
      rw [redP_apply, hcx.1, hcx.2]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b * smallerRoot p) p).2
        (Int.dvd_of_emod_eq_zero hmod)
      push_cast at this; exact this
    rw [hP, Ideal.mem_span_singleton'] at hxP
    obtain ⟨γ, hγ⟩ := hxP
    have hNx : Nz x = p := by unfold Nz; rw [hcx.1, hcx.2]; exact hN
    have hγ1 : Nz γ = 1 := by
      have := Nz_mul γ π
      rw [hγ, hNx, hNπ] at this
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
      have := mul_right_cancel₀ hp0 (this.symm.trans (one_mul _).symm)
      exact this
    have hspan : P p = Ideal.span {x} := by
      rw [hP, ← hγ, Ideal.span_singleton_mul_left_unit (isUnit_of_Nz_one γ hγ1)]
    rw [hspan, idealAsModule_span x 1 isUnit_one]
    congr 1; rw [show ((1 : OF) : F) = 1 from rfl, one_mul]
  ·
    have hsq' : (tauPlus (x : F) + tauMinus (x : F))^2 ≤ 68 * p := by
      rw [hsumR]; exact_mod_cast hsq
    have hs17 := sqrt17_sq
    have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hpR.le
    have hsp0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
    have h17pos : 0 < Real.sqrt 17 := by positivity
    have hinv : (4 + Real.sqrt 17)⁻¹ = Real.sqrt 17 - 4 := by
      exact (eq_inv_of_mul_eq_one_right (by nlinarith)).symm
    rw [hinv]
    have hle : tauPlus (x : F) + tauMinus (x : F) ≤ 2 * Real.sqrt 17 * Real.sqrt p := by
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      calc (tauPlus (x : F) + tauMinus (x : F))^2 ≤ 68 * p := hsq'
        _ = (2 * Real.sqrt 17 * Real.sqrt p)^2 := by rw [mul_pow, mul_pow, hs17, hsp]; ring
    have key : ∀ A B : ℝ, 0 < A → 0 < B → A * B = p → A + B ≤ 2 * Real.sqrt 17 * Real.sqrt p →
        (Real.sqrt 17 - 4) * Real.sqrt p ≤ A ∧ A ≤ (4 + Real.sqrt 17) * Real.sqrt p := by
      intro A B hA hB hAB' hle'
      have q : (A - (4 + Real.sqrt 17) * Real.sqrt p) * (A - (Real.sqrt 17 - 4) * Real.sqrt p) ≤ 0 := by
        have e : (A - (4 + Real.sqrt 17) * Real.sqrt p) * (A - (Real.sqrt 17 - 4) * Real.sqrt p)
            = A * (A + B - 2 * Real.sqrt 17 * Real.sqrt p) := by
          have : (4 + Real.sqrt 17) * (Real.sqrt 17 - 4) = 1 := by nlinarith
          linear_combination (Real.sqrt p)^2 * this + hsp - hAB'
        rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
      have h4 : 4 < Real.sqrt 17 := four_lt_sqrt17
      constructor
      · by_contra hc; push Not at hc
        have : A - (4 + Real.sqrt 17) * Real.sqrt p < 0 := by nlinarith
        nlinarith
      · by_contra hc; push Not at hc
        have : A - (Real.sqrt 17 - 4) * Real.sqrt p > 0 := by nlinarith
        nlinarith
    intro y hy
    rcases hy with rfl | hy
    · exact key _ _ hApos hBpos hAB hle
    · rw [Set.mem_singleton_iff] at hy; subst hy
      exact key _ _ hBpos hApos (by rw [mul_comm]; exact hAB) (by linarith)

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma Nz_unit (w : OF) (hw : IsUnit w) : Nz w = 1 ∨ Nz w = -1 := by
  obtain ⟨u, rfl⟩ := hw
  have h : Nz (u : OF) * Nz ((u⁻¹ : OFˣ) : OF) = 1 := by
    rw [← Nz_mul, Units.mul_inv]
    unfold Nz; rw [cu_one.1, cu_one.2]; ring
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

lemma tau_prod_Nz (z : OF) : tauPlus (z : F) * tauMinus (z : F) = (Nz z : ℝ) := by
  rw [tau_prod, ← Nz_cast]; push_cast; rfl

lemma unit_small (w : OF) (hw : IsUnit w) (h1 : 1 ≤ tauPlus (w : F)) (h2 : tauPlus (w : F) < 4 + Real.sqrt 17) :
    w = 1 := by
  have hN := Nz_unit w hw
  have hprod := tau_prod_Nz w
  obtain ⟨tA, tB⟩ := tau_coords w
  set A := tauPlus (w : F)
  set B := tauMinus (w : F)
  have hs := four_lt_sqrt17
  have hs5 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hBabs : |B| ≤ 1 := by
    have hAp : 0 < A := by linarith
    have : |A * B| = 1 := by rw [hprod]; rcases hN with h | h <;> simp [h]
    rw [abs_mul, abs_of_pos hAp] at this
    have : |B| = 1 / A := by field_simp; linarith
    rw [this, div_le_one hAp]; exact h1
  have hB1 := (abs_le.1 hBabs)
  have hdiff : A - B = (cv w : ℝ) * Real.sqrt 17 := by rw [tA, tB]; ring
  have hsum : A + B = 2 * (cu w : ℝ) + cv w := by rw [tA, tB]; ring
  have hv0 : 0 ≤ cv w := by
    have : (0 : ℝ) ≤ (cv w : ℝ) * Real.sqrt 17 := by rw [← hdiff]; linarith
    have := nonneg_of_mul_nonneg_left this (by positivity)
    exact_mod_cast this
  have hv2 : cv w ≤ 2 := by
    by_contra hc; push Not at hc
    have : (3 : ℝ) ≤ cv w := by exact_mod_cast hc
    nlinarith
  have hu1 : -1 ≤ cu w := by
    have : (-1 : ℝ) ≤ cu w := by nlinarith
    exact_mod_cast this
  have hu4 : cu w ≤ 4 := by
    have : (cu w : ℝ) ≤ 4.5 := by nlinarith
    have : (cu w : ℝ) < 5 := by linarith
    have : cu w < 5 := by exact_mod_cast this
    omega
  have hNd : Nz w = (cu w)^2 + cu w * cv w - 4 * (cv w)^2 := rfl
  have key : cu w = 1 ∧ cv w = 0 := by
    interval_cases hcv : cv w <;> interval_cases hcu : cu w <;> simp_all (config := {decide := true})
    all_goals (first | linarith | norm_num at h1 h2)
  apply NumberField.RingOfIntegers.ext
  rw [c_spec w, key.1, key.2]; ext <;> simp

noncomputable def epsU1 : OFˣ :=
  ⟨epsO, epsInv, epsO_mul_inv, by rw [mul_comm]; exact epsO_mul_inv⟩

lemma tau_epsU1 : tauPlus ((epsU1 : OF) : F) = 4 + Real.sqrt 17 ∧ tauMinus ((epsU1 : OF) : F) = 4 - Real.sqrt 17 := by
  show tauPlus (epsO : F) = _ ∧ tauMinus (epsO : F) = _
  rw [coe_epsO, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast; constructor <;> ring

lemma tau_epsU1_inv : tauPlus (((epsU1⁻¹ : OFˣ) : OF) : F) = (4 + Real.sqrt 17)⁻¹ ∧
    tauMinus (((epsU1⁻¹ : OFˣ) : OF) : F) = (4 - Real.sqrt 17)⁻¹ := by
  show tauPlus (epsInv : F) = _ ∧ tauMinus (epsInv : F) = _
  rw [coe_epsInv, (tau_mk _ _).1, (tau_mk _ _).2]; push_cast
  have h17 := sqrt17_sq
  have hs := four_lt_sqrt17
  constructor
  · symm; apply inv_eq_of_mul_eq_one_right; nlinarith
  · symm; apply inv_eq_of_mul_eq_one_right; nlinarith

lemma tau_epsU1_zpow (k : ℤ) : tauPlus (((epsU1 ^ k : OFˣ) : OF) : F) = (4 + Real.sqrt 17) ^ k ∧
    tauMinus (((epsU1 ^ k : OFˣ) : OF) : F) = (4 - Real.sqrt 17) ^ k := by
  have hs := four_lt_sqrt17
  have hne1 : (4 + Real.sqrt 17) ≠ 0 := by positivity
  have hne2 : (4 - Real.sqrt 17) ≠ 0 := by intro h; linarith
  induction k using Int.induction_on with
  | zero => simp [tauPlus, tauMinus]
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul, ih.1, ih.2, tau_epsU1.1, tau_epsU1.2,
      zpow_add_one₀ hne1, zpow_add_one₀ hne2]
    exact ⟨rfl, rfl⟩
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, coe_mulOF, tauPlus_mul, tauMinus_mul, ih.1, ih.2, tau_epsU1_inv.1,
      tau_epsU1_inv.2, zpow_sub_one₀ hne1, zpow_sub_one₀ hne2]
    exact ⟨rfl, rfl⟩

lemma unit_structure (w : OFˣ) : ∃ k : ℤ, (w : OF) = ((epsU1 ^ k : OFˣ) : OF) ∨
    (w : OF) = -((epsU1 ^ k : OFˣ) : OF) := by
  have hN := Nz_unit (w : OF) w.isUnit
  have hprod := tau_prod_Nz (w : OF)
  have hA0 : tauPlus ((w : OF) : F) ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod; rcases hN with h' | h' <;> rw [h'] at hprod <;> norm_num at hprod
  have hs := four_lt_sqrt17
  have he : 1 < 4 + Real.sqrt 17 := by linarith
  have main : ∀ w' : OFˣ, 0 < tauPlus ((w' : OF) : F) → ∃ k : ℤ, (w' : OF) = ((epsU1 ^ k : OFˣ) : OF) := by
    intro w' hpos
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow hpos he
    refine ⟨k, ?_⟩
    have hz : ((w' * epsU1 ^ (-k) : OFˣ) : OF) = 1 := by
      apply unit_small _ (Units.isUnit _)
      · rw [Units.val_mul, coe_mulOF, tauPlus_mul, (tau_epsU1_zpow (-k)).1, zpow_neg]
        rw [le_mul_inv_iff₀ (zpow_pos (by linarith) k), one_mul]; exact hk1
      · rw [Units.val_mul, coe_mulOF, tauPlus_mul, (tau_epsU1_zpow (-k)).1, zpow_neg]
        rw [mul_inv_lt_iff₀ (zpow_pos (by linarith) k), mul_comm, ← zpow_add_one₀ (show (4 + Real.sqrt 17) ≠ 0 by positivity)]; exact hk2
    have : w' * epsU1 ^ (-k) = 1 := Units.ext hz
    rw [mul_eq_one_iff_eq_inv, zpow_neg, inv_inv] at this
    rw [this]
  rcases hA0.lt_or_gt with h | h
  · obtain ⟨k, hk⟩ := main (-w) (by
      rw [Units.val_neg, show (((-(w : OF)) : OF) : F) = -((w : OF) : F) from rfl]
      unfold tauPlus at h ⊢; simp; linarith)
    exact ⟨k, Or.inr (by rw [← hk, Units.val_neg, neg_neg])⟩
  · obtain ⟨k, hk⟩ := main w h
    exact ⟨k, Or.inl hk⟩

lemma tp_unit_square (n : OF) (hn : IsUnit n) (htp : totallyPositive (n : F)) :
    ∃ η : OFˣ, n = (η : OF) * (η : OF) := by
  obtain ⟨u, rfl⟩ := hn
  obtain ⟨k, hk | hk⟩ := unit_structure u
  · have hm := htp.2
    rw [hk, (tau_epsU1_zpow k).2] at hm
    have hs := four_lt_sqrt17
    rcases Int.even_or_odd k with ⟨j, rfl⟩ | hodd
    · refine ⟨epsU1 ^ j, ?_⟩
      rw [hk, ← Units.val_mul, ← zpow_add]
    · exfalso
      have : (4 - Real.sqrt 17) ^ k < 0 := Odd.zpow_neg hodd (by linarith)
      linarith
  · exfalso
    have hp := htp.1
    rw [hk, show (((-((epsU1 ^ k : OFˣ) : OF)) : OF) : F) = -((((epsU1 ^ k : OFˣ) : OF)) : F) from rfl] at hp
    have h1 := (tau_epsU1_zpow k).1
    unfold tauPlus at hp h1
    simp at hp
    have : 0 < (4 + Real.sqrt 17) ^ k := zpow_pos (by positivity) k
    linarith

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower.LC
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

def normalized (n : ℕ) (I : Set D) : Prop :=
  locallyPrincipal (levelOrder n) I ∧
  (∀ R : Place, R.asIdeal ≠ Q → completed I R = completed (levelOrder n) R) ∧
  ∀ (R : Place) (hR : R.asIdeal = Q), ∃ u ∈ LamN 0, ∃ v ∈ LamN 0, u * v = 1 ∧
    e1 hR '' completed I R = (fun a => u * a) '' LamN n

noncomputable def cosetIdx (n : ℕ) (u : Matrix (Fin 2) (Fin 2) ℚ_[2]) : ℕ :=
  (PadicInt.toZModPow (n+1) (toPadicInt (u 0 1 / u 1 1))).val / 2

noncomputable def translationInv (t : ℕ) : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![1, -2*(t : ℚ_[2]); 0, 1]

lemma lc_idealEquivalent_equivalence : Equivalence idealEquivalent where
  refl I := ⟨1, by simp⟩
  symm := by
    rintro I J ⟨x, rfl⟩
    refine ⟨x⁻¹, ?_⟩
    rw [Set.image_image]; simp [← mul_assoc]
  trans := by
    rintro I J K ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨y * x, ?_⟩
    rw [Set.image_image]; simp [mul_assoc]

lemma lc_class_one_principal (A : Set D) (hA : isOrder A) (hcl : Nat.card (ClassSet A) = 1)
    (J : Set D) (hJ : locallyPrincipal A J) : ∃ h : Dˣ, J = (fun a => (h : D) * a) '' A := by
  have hAA : locallyPrincipal A A :=
    ⟨⟨hA.1, fun x hx a ha => hA.2.2 x hx a ha⟩, fun R => ⟨1, by simp⟩⟩
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 hcl
  have := Subsingleton.elim (α := ClassSet A) ⟨idealClass J, J, hJ, rfl⟩ ⟨idealClass A, A, hAA, rfl⟩
  have hq : idealClass J = idealClass A := congrArg Subtype.val this
  have hrel := (Equivalence.eqvGen_iff lc_idealEquivalent_equivalence).1 (Quot.eqvGen_exact hq)
  obtain ⟨x, hx⟩ := hrel
  refine ⟨x⁻¹, ?_⟩
  rw [hx, Set.image_image]; simp [← mul_assoc]

end RamanujanLiftTower136.Tower.LC

namespace RamanujanLiftTower136.Tower.LC
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

lemma lch_exists_approx (R : Place) (c : OF) (hc : c ∉ R.asIdeal) (m : ℕ) :
    ∃ t : OF, R.intValuation (1 - c * t) ≤ exp (-(m:ℤ)) := by
  obtain ⟨t, ht⟩ := Ideal.IsMaximal.exists_inv R.isMaximal hc
  obtain ⟨i, hi, hti⟩ := ht
  set a : OF := 1 - c * t with ha
  have haR : a ∈ R.asIdeal := by
    have : a = i := by rw [ha, ← hti]; ring
    rw [this]; exact hi
  refine ⟨t * ∑ i ∈ Finset.range m, a ^ i, ?_⟩
  have e : 1 - c * (t * ∑ i ∈ Finset.range m, a ^ i) = a ^ m := by
    rw [← mul_assoc, show c * t = 1 - a by rw [ha]; ring, mul_neg_geom_sum]; ring
  rw [e, HeightOneSpectrum.intValuation_le_pow_iff_mem]
  exact Ideal.pow_mem_pow haR m

lemma lch_v_coe (R : Place) (z : OF) :
    R.valuation F (z : F) = R.intValuation z := by
  rw [show ((z : F)) = algebraMap OF F z from rfl, HeightOneSpectrum.valuation_of_algebraMap]

lemma lch_inv_mem (L : Submodule OF D) (R : Place) (c : OF) (hc : c ∉ R.asIdeal)
    (y : D) (hy : y ∈ L) : localize R ((c : F)⁻¹ • y) ∈ completed (L : Set D) R := by
  choose t ht using lch_exists_approx R c hc
  have hvc : R.valuation F (c : F) = 1 := by
    rw [lch_v_coe]; exact HeightOneSpectrum.intValuation_eq_one_iff.2 hc
  have hlim : Tendsto (fun m => algebraMap F (LocalField R) ((t m : OF) : F)) atTop
      (𝓝 (algebraMap F (LocalField R) (c : F)⁻¹)) := by
    apply tendsto_of_v_le R
    intro m
    rw [← map_sub, vF_alg]
    have hc0 : (c : F) ≠ 0 := by
      intro h; apply hc; rw [(NumberField.RingOfIntegers.coe_eq_zero_iff).1 h]; exact R.asIdeal.zero_mem
    have e : ((t m : OF) : F) - (c : F)⁻¹ = (c : F)⁻¹ * (-(((1 - c * t m : OF)) : F)) := by
      push_cast; field_simp; ring
    rw [e, map_mul, Valuation.map_neg, map_inv₀, hvc, inv_one, one_mul, lch_v_coe]
    exact ht m
  have hc' := ((continuous_smul_local R (localize R y)).tendsto _).comp hlim
  have hc'' : Tendsto (fun m => localize R (((t m : OF) : F) • y)) atTop
      (𝓝 (localize R ((c : F)⁻¹ • y))) := by
    rw [localize_smul_H]
    refine hc'.congr (fun m => ?_)
    simp only [Function.comp_apply]
    rw [localize_smul_H]
  refine mem_closure_of_tendsto hc'' (Eventually.of_forall fun m => ⟨_, ?_, rfl⟩)
  rw [← smul_OF_D'']; exact L.smul_mem _ hy

lemma lch_add_mem (L : Submodule OF D) (R : Place) {a b : LocalD R}
    (ha : a ∈ completed (L : Set D) R) (hb : b ∈ completed (L : Set D) R) :
    a + b ∈ completed (L : Set D) R := by
  refine map_mem_closure₂ (f := fun a b : LocalD R => a + b) (continuous_add_local R) ha hb ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨x + y, L.add_mem hx hy, localize_add_H x y⟩

lemma lch_mulLeft (R : Place) (X : LocalD R) : Continuous (fun Z : LocalD R => X * Z) := by
  apply continuous_induced_rng.2
  have hc : ∀ i : Fin 4, Continuous (fun Z : LocalD R => (QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3)) Z i) :=
    fun i => (continuous_apply i).comp continuous_induced_dom
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  simp only [QuaternionAlgebra.equivTuple_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [QuaternionAlgebra.equivTuple_apply, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    apply_rules [Continuous.add, Continuous.sub, Continuous.neg, Continuous.mul, continuous_const]

lemma lch_mul2 (R : Place) : Continuous (fun p : LocalD R × LocalD R => p.1 * p.2) := by
  apply continuous_induced_rng.2
  have hc : ∀ i : Fin 4, Continuous (fun Z : LocalD R => (QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3)) Z i) :=
    fun i => (continuous_apply i).comp continuous_induced_dom
  have cf : Continuous (fun p : LocalD R × LocalD R => p.1) := continuous_fst
  have cs : Continuous (fun p : LocalD R × LocalD R => p.2) := continuous_snd
  have h0 := (hc 0).comp cf; have h1 := (hc 1).comp cf
  have h2 := (hc 2).comp cf; have h3 := (hc 3).comp cf
  have g0 := (hc 0).comp cs; have g1 := (hc 1).comp cs
  have g2 := (hc 2).comp cs; have g3 := (hc 3).comp cs
  simp only [Function.comp_def, QuaternionAlgebra.equivTuple_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3 g0 g1 g2 g3
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [QuaternionAlgebra.equivTuple_apply, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
    apply_rules [Continuous.add, Continuous.sub, Continuous.neg, Continuous.mul, continuous_const]

lemma lch_smul_OF (L : Submodule OF D) (R : Place) (c : OF) {q : LocalD R}
    (hq : q ∈ completed (L : Set D) R) :
    algebraMap F (LocalField R) (c : F) • q ∈ completed (L : Set D) R := by
  refine map_mem_closure (continuous_const_smul_local R _) hq ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(c : F) • x, ?_, localize_smul_H _ _⟩
  rw [← smul_OF_D'']; exact L.smul_mem _ hx

lemma lch_smul_LI (L : Submodule OF D) (R : Place) (t : LocalField R) (ht : Valued.v t ≤ 1)
    {q : LocalD R} (hq : q ∈ completed (L : Set D) R) : t • q ∈ completed (L : Set D) R := by
  choose z hz using dense_OF R t ht
  have hlim : Tendsto (fun N => algebraMap F (LocalField R) ((z N : OF) : F)) atTop (𝓝 t) := by
    apply tendsto_of_v_le R
    intro N; rw [Valuation.map_sub_swap]; exact hz N
  have hc := ((continuous_smul_local R q).tendsto t).comp hlim
  exact isClosed_closure.mem_of_tendsto hc (Eventually.of_forall fun N => lch_smul_OF L R _ hq)

noncomputable def lchSub (L : Submodule OF D) (R : Place) : Submodule (LocalIntegers R) (LocalD R) where
  carrier := completed (L : Set D) R
  add_mem' := lch_add_mem L R
  zero_mem' := subset_closure ⟨0, L.zero_mem, localize_zero R⟩
  smul_mem' := by
    intro c q hq
    rw [smul_LI]
    exact lch_smul_LI L R _ ((HeightOneSpectrum.mem_adicCompletionIntegers (R := OF) (K := F) R).1 c.2) hq

end RamanujanLiftTower136.Tower.LC

namespace RamanujanLiftTower136.Tower.LC
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

theorem completed_full (B : Set D) (hB : fullLattice B) (R : Place) :
    localFullLattice R (completed B R) := by
  obtain ⟨L', rfl, hfg, hspan⟩ := hB
  obtain ⟨S, hS⟩ := hfg
  set M : Submodule (LocalIntegers R) (LocalD R) := Submodule.span (LocalIntegers R) (localize R '' (S : Set D))
  have ha : M ≤ lchSub L' R := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact subset_closure ⟨s, hS ▸ Submodule.subset_span hs, rfl⟩
  have hb : localize R '' (L' : Set D) ⊆ M := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hS] at hx
    induction hx using Submodule.span_induction with
    | mem s hs => exact Submodule.subset_span ⟨s, hs, rfl⟩
    | zero => rw [localize_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [localize_add_H]; exact M.add_mem hx hy
    | smul c x _ hx =>
      rw [smul_OF_D'', localize_smul_H]
      have hv : algebraMap F (LocalField R) (c : F) ∈ LocalIntegers R :=
        (HeightOneSpectrum.mem_adicCompletionIntegers (R := OF) (K := F) R).2 (v_alg_le_one R c)
      have := M.smul_mem (⟨_, hv⟩ : LocalIntegers R) hx
      rwa [smul_LI] at this
  have hc : Submodule.span (LocalField R) (M : Set (LocalD R)) = ⊤ := by
    rw [eq_top_iff]
    have hloc : ∀ x : D, localize R x ∈ Submodule.span (LocalField R) (M : Set (LocalD R)) := by
      intro x
      have hx : x ∈ Submodule.span F (L' : Set D) := by rw [hspan]; trivial
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (hb ⟨x, hx, rfl⟩)
      | zero => rw [localize_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [localize_add_H]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [localize_smul_H]; exact Submodule.smul_mem _ _ hx
    intro q _
    rw [local_decompose R q]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hloc _)
  have hMfull : localFullLattice R (M : Set (LocalD R)) :=
    ⟨M, rfl, Submodule.fg_span ((S.finite_toSet).image _), hc⟩
  have hclosed := isClosed_lattice R _ hMfull
  have heq : completed (L' : Set D) R = (M : Set (LocalD R)) :=
    Set.Subset.antisymm (closure_minimal hb hclosed) ha
  rw [heq]; exact hMfull

theorem completed_mulLeft (z : Dˣ) (B : Set D) (R : Place) :
    completed ((fun a => (z : D) * a) '' B) R = (fun a => localize R (z : D) * a) '' completed B R := by
  let h : LocalD R ≃ₜ LocalD R :=
    { toFun := fun a => localize R (z : D) * a
      invFun := fun a => localize R ((z⁻¹ : Dˣ) : D) * a
      left_inv := fun a => by
        simp only [← mul_assoc, ← localize_mul, Units.inv_mul, localize_one, one_mul]
      right_inv := fun a => by
        simp only [← mul_assoc, ← localize_mul, Units.mul_inv, localize_one, one_mul]
      continuous_toFun := lch_mulLeft R _
      continuous_invFun := lch_mulLeft R _ }
  unfold completed
  have : localize R '' ((fun a => (z : D) * a) '' B) = h '' (localize R '' B) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun a _ => localize_mul R _ _
  rw [this, ← h.image_closure]; rfl

theorem completed_order_mul (A : Set D) (hA : isOrder A) (R : Place) :
    ∀ x ∈ completed A R, ∀ y ∈ completed A R, x * y ∈ completed A R := by
  intro x hx y hy
  refine map_mem_closure₂ (f := fun a b : LocalD R => a * b) (lch_mul2 R) hx hy ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨a * b, hA.2.2 a ha b hb, localize_mul R a b⟩

theorem one_mem_completed (A : Set D) (hA : isOrder A) (R : Place) : (1 : LocalD R) ∈ completed A R :=
  subset_closure ⟨1, hA.2.1, localize_one R⟩

theorem mem_of_local (A : Set D) (hA : fullLattice A) (x : D)
    (hx : ∀ R : Place, localize R x ∈ completed A R) : x ∈ A := by
  have := lattice_unique (fun R => completed A R) (fun R => completed_full A hA R) A hA (fun R => rfl)
  rw [this]; exact hx

theorem completed_finite (B : Set D) (hB : fullLattice B) :
    {R : Place | completed B R ≠ completed (orderLattice : Set D) R}.Finite := by
  obtain ⟨L', rfl, hfg, hspan⟩ := hB
  obtain ⟨b, hb0, hbO, hbL⟩ := B_sandwich L' hfg hspan
  refine (finite_bad b hb0).subset ?_
  intro R hR
  simp only [Set.mem_setOf_eq] at hR ⊢
  by_contra hnot
  have hbR : b ∉ R.asIdeal := by
    intro hmem; apply hnot
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem R b).2 hmem
  have hb0F : (b : F) ≠ 0 := fun h => hb0 ((NumberField.RingOfIntegers.coe_eq_zero_iff).1 h)
  apply hR
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨x, hx, rfl⟩
    have : x = (b : F)⁻¹ • ((b : F) • x) := by rw [smul_smul, inv_mul_cancel₀ hb0F, one_smul]
    rw [this]; exact lch_inv_mem orderLattice R b hbR _ (hbL x hx)
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨y, hy, rfl⟩
    have : y = (b : F)⁻¹ • ((b : F) • y) := by rw [smul_smul, inv_mul_cancel₀ hb0F, one_smul]
    rw [this]; exact lch_inv_mem L' R b hbR _ (hbO y hy)

theorem localFull_mulLeft (R : Place) (x : (LocalD R)ˣ) (L : Set (LocalD R))
    (hL : localFullLattice R L) : localFullLattice R ((fun a => (x : LocalD R) * a) '' L) := by
  obtain ⟨Λ, rfl, hfg, hspan⟩ := hL
  let f := LinearMap.mulLeft (LocalIntegers R) (x : LocalD R)
  refine ⟨Λ.map f, Submodule.map_coe f Λ, hfg.map f, ?_⟩
  let g := LinearMap.mulLeft (LocalField R) (x : LocalD R)
  have : (fun a => (x : LocalD R) * a) '' (Λ : Set (LocalD R)) = g '' (Λ : Set (LocalD R)) := rfl
  rw [this, Submodule.span_image, hspan, Submodule.map_top, eq_top_iff]
  intro q _
  refine ⟨((x⁻¹ : (LocalD R)ˣ) : LocalD R) * q, ?_⟩
  show (x : LocalD R) * (((x⁻¹ : (LocalD R)ˣ) : LocalD R) * q) = q
  rw [← mul_assoc, Units.mul_inv, one_mul]

end RamanujanLiftTower136.Tower.LC

namespace RamanujanLiftTower136.Tower.LC
open Classical IsDedekindDomain Topology WithZero Filter
open scoped Quaternion

lemma lc2_LamN_mul (R : Place) (hR : R.asIdeal = Q) {a b : Matrix (Fin 2) (Fin 2) ℚ_[2]}
    (ha : a ∈ LamN 0) (hb : b ∈ LamN 0) : a * b ∈ LamN 0 := by
  rw [← e1_image_level hR 0] at ha hb ⊢
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨x * y, completed_order_mul _ (levelOrder_isOrder 0) R x hx y hy, map_mul _ _ _⟩

lemma lc2_one_mem (n : ℕ) : (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈ LamN n := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · simp
  · simp

lemma lc2_LamN_sub (n : ℕ) {a : Matrix (Fin 2) (Fin 2) ℚ_[2]} (ha : a ∈ LamN n) : a ∈ LamN 0 := by
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨h1, h2.trans ?_, h3⟩
  simp only [zero_add, pow_one]
  calc ((1:ℝ)/2) ^ (n+1) = (1/2) * (1/2)^n := by ring
    _ ≤ (1/2) * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = 1/2 := by ring

lemma lc2_unit_mem (n : ℕ) (I J : Set D) (hI : normalized n I) (hJ : normalized n J) (z : Dˣ)
    (h : J = (fun a => (z : D) * a) '' I) : (z : D) ∈ levelOrder 0 := by
  apply mem_of_local _ (levelOrder_isOrder 0).1
  intro R
  have hJR : completed J R = (fun a => localize R (z : D) * a) '' completed I R := by
    rw [h]; exact completed_mulLeft z I R
  by_cases hR : R.asIdeal = Q
  · obtain ⟨u, hu, v, hv, huv, hIu⟩ := hI.2.2 R hR
    obtain ⟨u', hu', v', hv', huv', hJu⟩ := hJ.2.2 R hR
    have himg : e1 hR '' completed J R = (fun a => e1 hR (localize R (z : D)) * a) '' (e1 hR '' completed I R) := by
      rw [hJR, Set.image_image, Set.image_image]
      exact Set.image_congr fun a _ => map_mul _ _ _
    rw [hIu, hJu, Set.image_image] at himg
    have hmem : e1 hR (localize R (z : D)) * (u * 1) ∈ (fun a => u' * a) '' LamN n := by
      rw [himg]; exact ⟨1, lc2_one_mem n, rfl⟩
    obtain ⟨m, hm, hme⟩ := hmem
    have hz : e1 hR (localize R (z : D)) = u' * m * v := by
      calc e1 hR (localize R (z : D)) = e1 hR (localize R (z : D)) * (u * 1) * v := by
            rw [mul_one, mul_assoc, huv, mul_one]
        _ = u' * m * v := by rw [← hme]
    have hL : e1 hR (localize R (z : D)) ∈ LamN 0 := by
      rw [hz]; exact lc2_LamN_mul R hR (lc2_LamN_mul R hR hu' (lc2_LamN_sub n hm)) hv
    rw [← e1_image_level hR 0] at hL
    obtain ⟨y, hy, hye⟩ := hL
    rwa [(e1 hR).injective hye] at hy
  · have h1 := hI.2.1 R hR
    have h2 := hJ.2.1 R hR
    rw [h1, h2] at hJR
    have : localize R (z : D) * 1 ∈ completed (levelOrder n) R := by
      rw [hJR]; exact ⟨1, one_mem_completed _ (levelOrder_isOrder n) R, rfl⟩
    rw [mul_one, completed_level_eq n R hR, ← completed_level_eq 0 R hR] at this
    exact this

theorem rigid (n : ℕ) (honly : onlyScalarUnits (levelOrder 0)) (I J : Set D)
    (hI : normalized n I) (hJ : normalized n J) (z : Dˣ)
    (h : J = (fun a => (z : D) * a) '' I) : J = I := by
  have hz := lc2_unit_mem n I J hI hJ z h
  have h' : I = (fun a => ((z⁻¹ : Dˣ) : D) * a) '' J := by
    rw [h, Set.image_image]; simp [← mul_assoc]
  have hz' := lc2_unit_mem n J I hJ hI z⁻¹ h'
  obtain ⟨a, ha⟩ := (honly z).1 ⟨hz, hz'⟩
  obtain ⟨L', hL', -, -⟩ := hI.1.1.1
  rw [h, ha]
  have hs : ∀ x : D, scalar (algebraMap OF F (a : OF)) * x = ((a : OF) : F) • x := by
    intro x; rw [scalar, Algebra.smul_def]
  simp_rw [hs]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hL'] at hx ⊢
    show ((a : OF) : F) • x ∈ L'
    rw [← smul_OF_D'']; exact L'.smul_mem _ hx
  · intro x hx
    refine ⟨(((a⁻¹ : OFˣ) : OF) : F) • x, ?_, ?_⟩
    · rw [← hL'] at hx ⊢
      rw [← smul_OF_D'']; exact L'.smul_mem _ hx
    · show ((a : OF) : F) • ((((a⁻¹ : OFˣ) : OF) : F) • x) = x
      rw [smul_smul]
      have : ((a : OF) : F) * (((a⁻¹ : OFˣ) : OF) : F) = 1 := by
        have h1 : (a : OF) * ((a⁻¹ : OFˣ) : OF) = 1 := Units.mul_inv a
        exact_mod_cast congrArg (fun w : OF => (w : F)) h1
      rw [this, one_smul]

theorem unique_of_Q (n : ℕ) (I J : Set D) (hI : normalized n I) (hJ : normalized n J)
    (R0 : Place) (hR0 : R0.asIdeal = Q) (h : e1 hR0 '' completed I R0 = e1 hR0 '' completed J R0) :
    I = J := by
  have hall : ∀ R, completed J R = completed I R := by
    intro R
    by_cases hR : R.asIdeal = Q
    · have : R = R0 := HeightOneSpectrum.ext (hR.trans hR0.symm)
      subst this
      exact ((Set.image_injective.2 (e1 hR0).injective) h).symm
    · rw [hI.2.1 R hR, hJ.2.1 R hR]
  have hIf := hI.1.1.1
  have hJf := hJ.1.1.1
  have e1' := lattice_unique (fun R => completed I R) (fun R => completed_full I hIf R) I hIf (fun R => rfl)
  have e2' := lattice_unique (fun R => completed I R) (fun R => completed_full I hIf R) J hJf hall
  rw [e1', e2']

end RamanujanLiftTower136.Tower.LC

namespace RamanujanLiftTower136.Tower.LC
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

noncomputable def locU (R : Place) (z : Dˣ) : (LocalD R)ˣ where
  val := localize R (z : D)
  inv := localize R ((z⁻¹ : Dˣ) : D)
  val_inv := by rw [← localize_mul, Units.mul_inv, localize_one]
  inv_val := by rw [← localize_mul, Units.inv_mul, localize_one]

lemma lc1_image_mul {X : Type*} [Monoid X] (a b : X) (S : Set X) :
    (fun t => a * t) '' ((fun t => b * t) '' S) = (fun t => (a * b) * t) '' S := by
  rw [Set.image_image]; simp [mul_assoc]

lemma lc1_fullLattice_mulLeft (z : Dˣ) (I : Set D) (hI : fullLattice I) :
    fullLattice ((fun a => (z : D) * a) '' I) := by
  obtain ⟨M, hM, hfg, hspan⟩ := hI
  let f : D →ₗ[OF] D := (LinearMap.mulLeft F (z : D)).restrictScalars OF
  refine ⟨M.map f, ?_, hfg.map f, ?_⟩
  · rw [Submodule.map_coe, hM]; rfl
  · have : (fun a => (z : D) * a) '' I = (LinearMap.mulLeft F (z : D)) '' I := rfl
    rw [this, Submodule.span_image, hspan, Submodule.map_top, LinearMap.range_eq_top]
    intro w
    exact ⟨((z⁻¹ : Dˣ) : D) * w, by simp [← mul_assoc]⟩

theorem normalize (n : ℕ) (hcl : Nat.card (ClassSet (levelOrder 0)) = 1) (I : Set D)
    (hI : locallyPrincipal (levelOrder n) I) :
    ∃ z : Dˣ, normalized n ((fun a => (z : D) * a) '' I) := by
  obtain ⟨hIr, hloc⟩ := hI
  choose x hx using hloc
  have hE0 := levelOrder_isOrder 0
  have hEq : ∀ R : Place, R.asIdeal ≠ Q →
      completed (levelOrder n) R = completed (levelOrder 0) R := fun R hR => by
    rw [completed_level_eq n R hR, completed_level_eq 0 R hR]
  let L : (R : Place) → Set (LocalD R) :=
    fun R => (fun a => (x R : LocalD R) * a) '' completed (levelOrder 0) R
  have hfull : ∀ R, localFullLattice R (L R) := fun R =>
    localFull_mulLeft R (x R) _ (completed_full _ hE0.1 R)
  have hLI : ∀ R : Place, R.asIdeal ≠ Q → L R = completed I R := fun R hR => by
    rw [hx R, hEq R hR]
  have hfinite : {R | L R ≠ completed (orderLattice : Set D) R}.Finite := by
    have hQfin : {R : Place | R.asIdeal = Q}.Finite := by
      apply Set.Subsingleton.finite
      intro R1 h1 R2 h2
      exact HeightOneSpectrum.ext (h1.trans h2.symm)
    refine (hQfin.union (completed_finite I hIr.1)).subset ?_
    intro R hR
    by_cases hq : R.asIdeal = Q
    · exact Or.inl hq
    · right; show completed I R ≠ _; rw [← hLI R hq]; exact hR
  obtain ⟨hΛfull, hΛcomp, -, hΛright⟩ := local_to_global_lattices_P L hfull hfinite
  set Λ : Set D := {y | ∀ R, localize R y ∈ L R} with hΛdef
  have hΛr : rightIdeal (levelOrder 0) Λ := by
    refine hΛright _ hE0 (fun R => ⟨hfull R, ?_⟩)
    rintro _ ⟨c, hc, rfl⟩ a ha
    exact ⟨c * a, completed_order_mul _ hE0 R c hc a ha, by simp [mul_assoc]⟩
  have hΛlp : locallyPrincipal (levelOrder 0) Λ := ⟨hΛr, fun R => ⟨x R, hΛcomp R⟩⟩
  obtain ⟨y, hy⟩ := lc_class_one_principal _ hE0 hcl Λ hΛlp

  have hstar : ∀ R, L R = (fun a => localize R (y : D) * a) '' completed (levelOrder 0) R := by
    intro R; rw [← hΛcomp R, hy, completed_mulLeft]
  have hzy : ∀ R : Place, localize R ((y⁻¹ : Dˣ) : D) * localize R (y : D) = 1 := fun R => by
    rw [← localize_mul, Units.inv_mul, localize_one]
  refine ⟨y⁻¹, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨lc1_fullLattice_mulLeft _ I hIr.1, ?_⟩, fun R => ⟨locU R y⁻¹ * x R, ?_⟩⟩
    · rintro _ ⟨i, hi, rfl⟩ a ha
      exact ⟨i * a, hIr.2 i hi a ha, by simp [mul_assoc]⟩
    · rw [completed_mulLeft, hx R, lc1_image_mul]; rfl
  · intro R hR
    rw [completed_mulLeft, ← hLI R hR, hstar R, lc1_image_mul, hzy R, hEq R hR]
    simp
  · intro R hR
    have h1 : (1 : LocalD R) ∈ completed (levelOrder 0) R := one_mem_completed _ hE0 R

    set w : (LocalD R)ˣ := locU R y⁻¹ * x R with hw
    have hxmem : (x R : LocalD R) ∈ L R := ⟨1, h1, mul_one _⟩
    rw [hstar R] at hxmem
    obtain ⟨c, hc, hcx⟩ := hxmem
    have hymem : localize R (y : D) ∈ L R := by rw [hstar R]; exact ⟨1, h1, mul_one _⟩
    obtain ⟨d, hd, hdy⟩ := hymem
    simp only at hdy hcx
    have hwc : (w : LocalD R) = c := by
      simp only [hw, Units.val_mul]
      show localize R ((y⁻¹ : Dˣ) : D) * (x R : LocalD R) = c
      rw [← hcx, ← mul_assoc, hzy R, one_mul]
    have hwd : ((w⁻¹ : (LocalD R)ˣ) : LocalD R) = d := by
      have : (w : LocalD R) * d = 1 := by
        simp only [hw, Units.val_mul]
        show localize R ((y⁻¹ : Dˣ) : D) * (x R : LocalD R) * d = 1
        rw [mul_assoc, hdy, hzy R]
      calc ((w⁻¹ : (LocalD R)ˣ) : LocalD R) = ((w⁻¹ : (LocalD R)ˣ) : LocalD R) * ((w : LocalD R) * d) := by
            rw [this, mul_one]
        _ = d := by rw [← mul_assoc, Units.inv_mul, one_mul]
    refine ⟨e1 hR w, ?_, e1 hR ((w⁻¹ : (LocalD R)ˣ) : LocalD R), ?_, ?_, ?_⟩
    · rw [← e1_image_level hR 0]; exact ⟨w, hwc ▸ hc, rfl⟩
    · rw [← e1_image_level hR 0]; exact ⟨_, hwd ▸ hd, rfl⟩
    · rw [← map_mul, Units.mul_inv, map_one]
    · rw [completed_mulLeft, hx R, lc1_image_mul, ← e1_image_level hR n, Set.image_image,
        Set.image_image]
      congr 1
      funext a
      rw [map_mul]; rfl

end RamanujanLiftTower136.Tower.LC

namespace RamanujanLiftTower136.Tower.LC
open Classical

abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ_[2]

lemma lc3_na_sub {a b : ℚ_[2]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]; exact na_le ha (by rwa [norm_neg])

lemma lc3_mul_le {a b : ℚ_[2]} {r : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ r) : ‖a * b‖ ≤ r := smul_le ha hb
lemma lc3_mul_le' {a b : ℚ_[2]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ r := by
  rw [mul_comm]; exact smul_le hb ha

lemma lc3_entry_mul (a b : M2) (i j : Fin 2) : (a * b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma lamN_mul (n : ℕ) {a b : M2} (ha : a ∈ LamN n) (hb : b ∈ LamN n) : a * b ∈ LamN n := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [lc3_entry_mul]; exact na_le (lc3_mul_le (ha1 _ _) (hb1 _ _)) (lc3_mul_le (ha1 _ _) (hb1 _ _))
  · rw [lc3_entry_mul]; exact na_le (lc3_mul_le (ha1 _ _) hb2) (lc3_mul_le' ha2 (hb1 _ _))
  · rw [lc3_entry_mul]; exact na_le (lc3_mul_le' ha3 (hb1 _ _)) (lc3_mul_le (ha1 _ _) hb3)

lemma one_mem_lamN (n : ℕ) : (1 : M2) ∈ LamN n := by
  refine ⟨fun i j => ?_, by simp, by simp⟩
  fin_cases i <;> fin_cases j <;> simp

lemma lamN_mono (n : ℕ) {a : M2} (ha : a ∈ LamN n) : a ∈ LamN 0 := by
  refine ⟨ha.1, le_trans ha.2.1 ?_, ha.2.2⟩
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma lc3_norm_le_half (x : ℚ_[2]) (h : ‖x‖ < 1) : ‖x‖ ≤ 1/2 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Padic.norm_eq_zpow_neg_valuation hx] at h ⊢
  have : (2:ℝ) ^ (-x.valuation) < 2 ^ (0:ℤ) := by simpa using h
  have hv : 0 < x.valuation := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 this; omega
  calc ((2:ℕ):ℝ) ^ (-x.valuation) ≤ (2:ℝ) ^ (-1:ℤ) := by
        push_cast; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 1/2 := by norm_num

lemma det_norm_le {a : M2} (ha : ∀ i j, ‖a i j‖ ≤ 1) : ‖a.det‖ ≤ 1 := by
  rw [Matrix.det_fin_two]; exact lc3_na_sub (lc3_mul_le (ha _ _) (ha _ _)) (lc3_mul_le (ha _ _) (ha _ _))

section unitfacts
variable {u v : M2} (hu : u ∈ LamN 0) (hv : v ∈ LamN 0) (huv : u * v = 1)
include hu hv huv

lemma det_unit : ‖u.det‖ = 1 := by
  have h : u.det * v.det = 1 := by rw [← Matrix.det_mul, huv, Matrix.det_one]
  have h1 := det_norm_le hu.1
  have h2 := det_norm_le hv.1
  have h3 : ‖u.det‖ * ‖v.det‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg u.det, norm_nonneg v.det]

lemma u11_unit : ‖u 1 1‖ = 1 := by
  have hd := det_unit hu hv huv
  by_contra hne
  have hlt : ‖u 1 1‖ < 1 := lt_of_le_of_ne (hu.1 1 1) hne
  have h1 : ‖u 0 0 * u 1 1‖ ≤ 1/2 := lc3_mul_le (hu.1 0 0) (lc3_norm_le_half _ hlt)
  have h2 : ‖u 0 1 * u 1 0‖ ≤ 1/2 := lc3_mul_le (hu.1 0 1) hu.2.2
  have := lc3_na_sub h1 h2
  rw [← Matrix.det_fin_two] at this
  linarith

lemma inv_entries : v 0 0 = u.det⁻¹ * u 1 1 ∧ v 0 1 = -(u.det⁻¹ * u 0 1) := by
  have hd : u.det ≠ 0 := by
    intro h; have := det_unit hu hv huv; rw [h, norm_zero] at this; exact zero_ne_one this
  have hv' : v = u⁻¹ := (Matrix.inv_eq_right_inv huv).symm
  rw [hv', Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp
end unitfacts

lemma u01_div (u : M2) (hu : u ∈ LamN 0) (h11 : ‖u 1 1‖ = 1) : ‖u 0 1 / u 1 1‖ ≤ 1/2 := by
  rw [norm_div, h11, div_one]; simpa using hu.2.1

lemma vw_mem_iff (n : ℕ) {u v w x : M2} (hu : u ∈ LamN 0) (hv : v ∈ LamN 0) (huv : u * v = 1)
    (hw : w ∈ LamN 0) (hx : x ∈ LamN 0) (hwx : w * x = 1) :
    v * w ∈ LamN n ↔ ‖u 0 1 / u 1 1 - w 0 1 / w 1 1‖ ≤ (1/2 : ℝ)^(n+1) := by
  have hvw := lamN_mul 0 hv hw
  have hd := det_unit hu hv huv
  have hu11 := u11_unit hu hv huv
  have hw11 := u11_unit hw hx hwx
  obtain ⟨e0, e1'⟩ := inv_entries hu hv huv
  have hu0 : u 1 1 ≠ 0 := by intro h; rw [h, norm_zero] at hu11; exact zero_ne_one hu11
  have hw0 : w 1 1 ≠ 0 := by intro h; rw [h, norm_zero] at hw11; exact zero_ne_one hw11
  have hdet0 : u.det ≠ 0 := by intro h; rw [h, norm_zero] at hd; exact zero_ne_one hd
  have key : (v * w) 0 1 = -(u.det⁻¹ * u 1 1 * w 1 1) * (u 0 1 / u 1 1 - w 0 1 / w 1 1) := by
    rw [lc3_entry_mul, e0, e1']; field_simp; ring
  have hn : ‖(v * w) 0 1‖ = ‖u 0 1 / u 1 1 - w 0 1 / w 1 1‖ := by
    rw [key, norm_mul, norm_neg, norm_mul, norm_mul, norm_inv, hd, hu11, hw11]; simp
  constructor
  · intro h; rw [← hn]; exact h.2.1
  · intro h; exact ⟨hvw.1, by rw [hn]; exact h, hvw.2.2⟩

lemma lc3_toPadicInt (α : ℚ_[2]) (h : ‖α‖ ≤ 1) : ((toPadicInt α : ℤ_[2]) : ℚ_[2]) = α := by
  simp [toPadicInt, h]

lemma lc3_even_val (n : ℕ) (α : ℚ_[2]) (h : ‖α‖ ≤ 1/2) :
    Even (PadicInt.toZModPow (n+1) (toPadicInt α)).val := by
  obtain ⟨b, hb⟩ := (norm_le_pow_iff α 1).1 (by simpa using h)
  have : toPadicInt α = 2 * b := by
    apply Subtype.ext
    rw [lc3_toPadicInt α (h.trans (by norm_num))]; simpa using hb
  rw [this, map_mul, ZMod.val_mul]
  have h2 : (2 : ℤ_[2]) = ((2:ℕ) : ℤ_[2]) := by norm_num
  rw [h2, map_natCast, ZMod.val_natCast]
  have hm : 2 ∣ 2 ^ (n+1) := dvd_pow_self 2 (by omega)
  rw [Nat.even_iff, Nat.mod_mod_of_dvd _ hm, Nat.mul_mod, Nat.mod_mod_of_dvd _ hm]
  simp

lemma idx_iff (n : ℕ) (α β : ℚ_[2]) (hα : ‖α‖ ≤ 1/2) (hβ : ‖β‖ ≤ 1/2) :
    ‖α - β‖ ≤ (1/2 : ℝ)^(n+1) ↔
      (PadicInt.toZModPow (n+1) (toPadicInt α)).val / 2 = (PadicInt.toZModPow (n+1) (toPadicInt β)).val / 2 := by
  have ea := lc3_toPadicInt α (hα.trans (by norm_num))
  have eb := lc3_toPadicInt β (hβ.trans (by norm_num))
  have hev1 := lc3_even_val n α hα
  have hev2 := lc3_even_val n β hβ
  have step1 : ‖α - β‖ ≤ (1/2 : ℝ)^(n+1) ↔ toPadicInt α - toPadicInt β ∈ RingHom.ker (PadicInt.toZModPow (n+1) : ℤ_[2] →+* _) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]
    push_cast; rw [ea, eb]
    have hp : (2:ℝ) ^ (-((n:ℤ) + 1)) = (1/2:ℝ)^(n+1) := by
      rw [zpow_neg, show ((n:ℤ)+1) = ((n+1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, one_div, inv_pow]
    rw [hp]
  rw [step1, RingHom.mem_ker, map_sub, sub_eq_zero]
  constructor
  · intro h; rw [h]
  · intro h
    apply ZMod.val_injective
    obtain ⟨a, ha⟩ := hev1; obtain ⟨b, hb⟩ := hev2
    omega

theorem cosetIdx_lt (n : ℕ) (u : Matrix (Fin 2) (Fin 2) ℚ_[2]) (hu : u ∈ LamN 0) :
    cosetIdx n u < 2^n := by
  unfold cosetIdx
  have := ZMod.val_lt (PadicInt.toZModPow (n+1) (toPadicInt (u 0 1 / u 1 1)))
  exact Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact this)

theorem coset_eq_iff (n : ℕ) (u v w x : Matrix (Fin 2) (Fin 2) ℚ_[2]) (hu : u ∈ LamN 0) (hv : v ∈ LamN 0)
    (huv : u * v = 1) (hw : w ∈ LamN 0) (hx : x ∈ LamN 0) (hwx : w * x = 1) :
    (fun a => u * a) '' LamN n = (fun a => w * a) '' LamN n ↔ cosetIdx n u = cosetIdx n w := by
  have hvu : v * u = 1 := mul_eq_one_comm.1 huv
  have hxw : x * w = 1 := mul_eq_one_comm.1 hwx
  have hα := u01_div u hu (u11_unit hu hv huv)
  have hβ := u01_div w hw (u11_unit hw hx hwx)
  have c1 := vw_mem_iff n hu hv huv hw hx hwx
  have c2 := vw_mem_iff n hw hx hwx hu hv huv
  rw [norm_sub_rev] at c2
  unfold cosetIdx
  rw [← idx_iff n _ _ hα hβ]
  constructor
  · intro h
    have : w ∈ (fun a => u * a) '' LamN n := by rw [h]; exact ⟨1, one_mem_lamN n, mul_one w⟩
    obtain ⟨a, ha, hwa⟩ := this
    apply c1.1
    rw [← hwa, ← mul_assoc, hvu, one_mul]; exact ha
  · intro h
    have h1 := c1.2 h
    have h2 := c2.2 h
    apply Set.Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨x * u * a, lamN_mul n h2 ha, ?_⟩
      simp only; rw [← mul_assoc, ← mul_assoc, hwx, one_mul]
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨v * w * a, lamN_mul n h1 ha, ?_⟩
      simp only; rw [← mul_assoc, ← mul_assoc, huv, one_mul]

lemma norm_natCast_le (k : ℕ) : ‖(k : ℚ_[2])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := 2) (k : ℤ); exact_mod_cast this

lemma norm_two_mul_le (k : ℕ) : ‖2 * (k : ℚ_[2])‖ ≤ 1/2 := by
  rw [norm_mul, norm_two_Q2]
  have := norm_natCast_le k
  nlinarith [norm_nonneg (k : ℚ_[2])]

theorem translation_mem (k : ℕ) : translation k ∈ LamN 0 ∧ translationInv k ∈ LamN 0 ∧
    translation k * translationInv k = 1 := by
  have h2 := norm_two_mul_le k
  have h1 : ‖2 * (k:ℚ_[2])‖ ≤ 1 := h2.trans (by norm_num)
  have h1' : ‖(2:ℚ_[2])‖ * ‖(k:ℚ_[2])‖ ≤ 1 := by rw [← norm_mul]; exact h1
  refine ⟨⟨fun i j => ?_, ?_, ?_⟩, ⟨fun i j => ?_, ?_, ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [translation, h1']
  · simpa [translation] using h2
  · simp [translation]
  · fin_cases i <;> fin_cases j <;> simp [translationInv, norm_neg, h1']
  · simpa [translationInv, norm_neg] using h2
  · simp [translationInv]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [translation, translationInv, Matrix.mul_apply, Fin.sum_univ_two]

theorem cosetIdx_translation (n k : ℕ) (hk : k < 2^n) : cosetIdx n (translation k) = k := by
  unfold cosetIdx
  have e : translation k 0 1 / translation k 1 1 = ((2 * k : ℕ) : ℚ_[2]) := by
    simp [translation]
  rw [e]
  have h1 : ‖(((2 * k : ℕ)) : ℚ_[2])‖ ≤ 1 := norm_natCast_le _
  have : toPadicInt (((2 * k : ℕ)) : ℚ_[2]) = ((2 * k : ℕ) : ℤ_[2]) := by
    apply Subtype.ext; rw [lc3_toPadicInt _ h1]; simp
  rw [this, map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  omega

end RamanujanLiftTower136.Tower.LC

namespace RamanujanLiftTower136.Tower.LC
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

noncomputable def tUnit {R : Place} (hR : R.asIdeal = Q) (k : ℕ) : (LocalD R)ˣ where
  val := (e1 hR).symm (translation k)
  inv := (e1 hR).symm (translationInv k)
  val_inv := by rw [← map_mul, (translation_mem k).2.2, map_one]
  inv_val := by
    rw [← map_mul, mul_eq_one_comm.1 (translation_mem k).2.2, map_one]

lemma tUnit_image {R : Place} (hR : R.asIdeal = Q) (n k : ℕ) :
    (e1 hR).symm '' ((fun a => translation k * a) '' LamN n) =
      (fun a => ((tUnit hR k : (LocalD R)ˣ) : LocalD R) * a) '' completed (levelOrder n) R := by
  rw [← e1_image_level hR n, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro c _
  simp [tUnit, map_mul]

lemma e1_tUnit_image {R : Place} (hR : R.asIdeal = Q) (n k : ℕ) :
    e1 hR '' ((fun a => ((tUnit hR k : (LocalD R)ˣ) : LocalD R) * a) '' completed (levelOrder n) R) =
      (fun a => translation k * a) '' LamN n := by
  rw [← tUnit_image, Set.image_image]; simp

noncomputable def Lrel (n k : ℕ) (R : Place) : Set (LocalD R) :=
  if hR : R.asIdeal = Q then
    (fun a => ((tUnit hR k : (LocalD R)ˣ) : LocalD R) * a) '' completed (levelOrder n) R
  else completed (levelOrder n) R

lemma Lrel_full (n k : ℕ) (R : Place) : localFullLattice R (Lrel n k R) := by
  have hc := completed_full (levelOrder n) (levelOrder_isOrder n).1 R
  unfold Lrel
  split_ifs with hR
  · exact localFull_mulLeft R _ _ hc
  · exact hc

lemma Lrel_finite (n k : ℕ) :
    {R : Place | Lrel n k R ≠ completed (orderLattice : Set D) R}.Finite := by
  apply Set.Subsingleton.finite
  intro R hR R' hR'
  have h1 : R.asIdeal = Q := by
    by_contra h; apply hR; simp only [Lrel, dif_neg h]; exact completed_level_eq n R h
  have h2 : R'.asIdeal = Q := by
    by_contra h; apply hR'; simp only [Lrel, dif_neg h]; exact completed_level_eq n R' h
  exact HeightOneSpectrum.ext (h1.trans h2.symm)

theorem realize (n k : ℕ) : ∃ I : Set D, normalized n I ∧
    ∀ (R : Place) (hR : R.asIdeal = Q), e1 hR '' completed I R = (fun a => translation k * a) '' LamN n := by
  obtain ⟨hfullA, hcomp, -, hright⟩ :=
    local_to_global_lattices_P (Lrel n k) (Lrel_full n k) (Lrel_finite n k)
  set I : Set D := {x | ∀ R, localize R x ∈ Lrel n k R} with hIdef
  have hA := levelOrder_isOrder n
  have hQ : ∀ (R : Place) (hR : R.asIdeal = Q), e1 hR '' completed I R =
      (fun a => translation k * a) '' LamN n := by
    intro R hR
    rw [hcomp R]; simp only [Lrel, dif_pos hR]; exact e1_tUnit_image hR n k
  refine ⟨I, ⟨⟨?_, fun R => ?_⟩, fun R hR => ?_, fun R hR => ?_⟩, hQ⟩
  · apply hright _ hA
    intro R
    refine ⟨Lrel_full n k R, ?_⟩
    intro y hy a ha
    unfold Lrel at hy ⊢
    split_ifs at hy ⊢ with hR
    · obtain ⟨c, hc, rfl⟩ := hy
      exact ⟨c * a, completed_order_mul _ hA R c hc a ha, by simp [mul_assoc]⟩
    · exact completed_order_mul _ hA R y hy a ha
  · rw [hcomp R]
    unfold Lrel
    split_ifs with hR
    · exact ⟨tUnit hR k, rfl⟩
    · exact ⟨1, by simp⟩
  · rw [hcomp R]; simp only [Lrel, dif_neg hR]
  · obtain ⟨hu, hv, huv⟩ := translation_mem k
    exact ⟨translation k, hu, translationInv k, hv, huv, hQ R hR⟩

end RamanujanLiftTower136.Tower.LC

namespace RamanujanLiftTower136.Tower.LC
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma dyadicOrder_eq_LamN (n : ℕ) : dyadicOrder n = LamN n := by
  ext a
  simp only [dyadicOrder, LamN, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, ⟨b, hb⟩, ⟨c, hc⟩⟩
    refine ⟨h1, (norm_le_pow_iff _ _).2 ⟨b, hb⟩, ?_⟩
    have := (norm_le_pow_iff (a 1 0) 1).2 ⟨c, by rw [hc]; ring⟩
    simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (norm_le_pow_iff _ _).1 h2, ?_⟩
    obtain ⟨c, hc⟩ := (norm_le_pow_iff (a 1 0) 1).1 (by simpa using h3)
    exact ⟨c, by rw [hc]; ring⟩

lemma coord_eq (n : ℕ) (t : Vertex n) :
    coordinateIdeal n t = {x | ∀ R, localize R x ∈ Lrel n t.val R} := by
  ext x
  simp only [coordinateIdeal, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, a, ha, hpsi⟩ R
    unfold Lrel
    split_ifs with hR
    · have hm : e1 hR (localize R x) ∈ (fun a => translation t.val * a) '' LamN n :=
        ⟨a, dyadicOrder_eq_LamN n ▸ ha, by rw [e1_localize, hpsi]⟩
      rw [← e1_tUnit_image hR n t.val] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      rwa [(e1 hR).injective hyx] at hy
    · rw [completed_level_eq n R hR]; exact h1 R hR
  · intro h
    refine ⟨fun R hR => ?_, ?_⟩
    · have := h R; simp only [Lrel, dif_neg hR] at this; rwa [completed_level_eq n R hR] at this
    · obtain ⟨R0, hR0⟩ := exists_placeQ
      have := h R0; simp only [Lrel, dif_pos hR0] at this
      have hm : e1 hR0 (localize R0 x) ∈ (fun a => translation t.val * a) '' LamN n := by
        rw [← e1_tUnit_image hR0 n t.val]; exact ⟨_, this, rfl⟩
      obtain ⟨a, ha, hax⟩ := hm
      refine ⟨a, dyadicOrder_eq_LamN n ▸ ha, ?_⟩
      rw [← e1_localize hR0, ← hax]

lemma coord_normalized (n : ℕ) (t : Vertex n) : normalized n (coordinateIdeal n t) ∧
    ∀ (R : Place) (hR : R.asIdeal = Q),
      e1 hR '' completed (coordinateIdeal n t) R = (fun a => translation t.val * a) '' LamN n := by
  obtain ⟨hfullA, hcomp, -, hright⟩ :=
    local_to_global_lattices_P (Lrel n t.val) (Lrel_full n t.val) (Lrel_finite n t.val)
  rw [coord_eq]
  set I : Set D := {x | ∀ R, localize R x ∈ Lrel n t.val R} with hIdef
  have hA := levelOrder_isOrder n
  have hQ : ∀ (R : Place) (hR : R.asIdeal = Q), e1 hR '' completed I R =
      (fun a => translation t.val * a) '' LamN n := by
    intro R hR
    rw [hcomp R]; simp only [Lrel, dif_pos hR]; exact e1_tUnit_image hR n t.val
  refine ⟨⟨⟨?_, fun R => ?_⟩, fun R hR => ?_, fun R hR => ?_⟩, hQ⟩
  · apply hright _ hA
    intro R
    refine ⟨Lrel_full n t.val R, ?_⟩
    intro y hy a ha
    unfold Lrel at hy ⊢
    split_ifs at hy ⊢ with hR
    · obtain ⟨c, hc, rfl⟩ := hy
      exact ⟨c * a, completed_order_mul _ hA R c hc a ha, by simp [mul_assoc]⟩
    · exact completed_order_mul _ hA R y hy a ha
  · rw [hcomp R]
    unfold Lrel
    split_ifs with hR
    · exact ⟨tUnit hR t.val, rfl⟩
    · exact ⟨1, by simp⟩
  · rw [hcomp R]; simp only [Lrel, dif_neg hR]
  · obtain ⟨hu, hv, huv⟩ := translation_mem t.val
    exact ⟨translation t.val, hu, translationInv t.val, hv, huv, hQ R hR⟩

theorem vertexClass_bijOn (n : ℕ) (hcl : Nat.card (ClassSet (levelOrder 0)) = 1)
    (honly : onlyScalarUnits (levelOrder 0)) :
    Set.BijOn (vertexClass n) Set.univ (classSet (levelOrder n)) := by
  obtain ⟨R0, hR0⟩ := exists_placeQ
  refine ⟨fun t _ => ⟨coordinateIdeal n t, (coord_normalized n t).1.1, rfl⟩, ?_, ?_⟩
  · intro s _ t _ hst
    obtain ⟨z, hz⟩ := (Equivalence.eqvGen_iff lc_idealEquivalent_equivalence).1 (Quot.eqvGen_exact hst)
    have heq := rigid n honly _ _ (coord_normalized n s).1 (coord_normalized n t).1 z hz
    have hs := (coord_normalized n s).2 R0 hR0
    have ht := (coord_normalized n t).2 R0 hR0
    rw [heq] at ht
    obtain ⟨a1, a2, a3⟩ := translation_mem s.val
    obtain ⟨b1, b2, b3⟩ := translation_mem t.val
    have hidx := (coset_eq_iff n _ _ _ _ b1 b2 b3 a1 a2 a3).1 (by rw [← ht, ← hs])
    rw [cosetIdx_translation n _ (ZMod.val_lt s), cosetIdx_translation n _ (ZMod.val_lt t)] at hidx
    exact (ZMod.val_injective _ hidx).symm
  · rintro c ⟨I, hI, rfl⟩
    obtain ⟨z, hz⟩ := normalize n hcl I hI
    obtain ⟨u, hu, v, hv, huv, hue⟩ := hz.2.2 R0 hR0
    have hk := cosetIdx_lt n u hu
    set k := cosetIdx n u
    refine ⟨(k : ZMod (2^n)), trivial, ?_⟩
    have hval : ((k : ZMod (2^n))).val = k := ZMod.val_cast_of_lt hk
    obtain ⟨b1, b2, b3⟩ := translation_mem ((k : ZMod (2^n))).val
    have hset : (fun a => u * a) '' LamN n =
        (fun a => translation ((k : ZMod (2^n))).val * a) '' LamN n := by
      rw [coset_eq_iff n _ _ _ _ hu hv huv b1 b2 b3, hval, cosetIdx_translation n k hk]
    have heq := unique_of_Q n _ _ hz (coord_normalized n _).1 R0 hR0
      (by rw [hue, (coord_normalized n _).2 R0 hR0, hset])
    show idealClass (coordinateIdeal n _) = idealClass I
    rw [← heq]
    apply Quot.sound
    refine ⟨z⁻¹, ?_⟩
    rw [Set.image_image]; simp [← mul_assoc]

end RamanujanLiftTower136.Tower.LC

open RamanujanLiftTower136.Tower in
theorem solution (p n : ℕ) (hp : admissible p) (hn : 1 ≤ n) :
  Set.BijOn (vertexClass n) Set.univ (classSet (levelOrder n)) ∧
  (∀ I : Set D, locallyPrincipal (levelOrder n) I →
    {J : Set D | primeNeighbor p (levelOrder n) I J}.Finite ∧
    Nat.card {J : Set D // primeNeighbor p (levelOrder n) I J} = p+1) ∧
  ∀ (h : IdealClass → ℂ) (t : Vertex n),
    adjacency p n (fun s => h (vertexClass n s)) t =
      hecke p (levelOrder n) h (vertexClass n t) :=
  ⟨LC.vertexClass_bijOn n level_zero_class_number_one level_zero_units,
    fun I hI => prime_neighbor_count p n hp hn I hI,
    fun h t => adjacency_hecke_equation p n hp hn h t⟩
