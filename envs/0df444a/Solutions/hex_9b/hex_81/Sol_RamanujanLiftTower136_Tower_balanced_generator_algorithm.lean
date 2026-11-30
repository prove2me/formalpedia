-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.balanced_generator_algorithm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:42:24.886884+00:00
-- url     : https://prove2.me/submissions/bd988162-2e28-4416-a528-201320a17539

import Definitions.hex_cc.hex_41.Def_RLT136_LibA
import Definitions.hex_91.hex_43.Def_RamanujanLiftTower136_Tower_Computation
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_ea.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_BinaryDiv
import Definitions.hex_be.hex_b7.Def_Complexitylib_0ebd467_Computability_PolyTime_Int_ExactDiv
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Theorems.hex_ac.hex_e2.Thm_HypergraphUnreliability_FPRAS_finite_tm2_of_polyTime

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


namespace RamanujanLiftTower136.Tower.BG

def Qf (v : ℤ × ℤ) : ℤ := (2*v.1+v.2)^2 + 17*v.2^2

def Bf (v w : ℤ × ℤ) : ℤ := (2*v.1+v.2)*(2*w.1+w.2) + 17*(v.2*w.2)

def gstep (st : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let ν := (2 * Bf st.1 st.2 + Qf st.1) / (2 * Qf st.1)
  let w : ℤ × ℤ := (st.2.1 - ν * st.1.1, st.2.2 - ν * st.1.2)
  if Qf w < Qf st.1 then (w, st.1) else (st.1, w)

def ginit (p s : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) := (((p : ℤ), 0), (-(s : ℤ), 1))

def testB (p s : ℕ) (v : ℤ × ℤ) : Bool :=
  decide (v.1^2 + v.1*v.2 - 4*v.2^2 = (p : ℤ)) && decide (0 < 2*v.1+v.2) &&
  decide ((2*v.1+v.2)^2 ≤ 68*(p : ℤ)) && decide ((v.1 + v.2*(s : ℤ)) % (p : ℤ) = 0)

def cands (st : (ℤ × ℤ) × (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (List.range 17).flatMap (fun (i : ℕ) => (List.range 17).map (fun (j : ℕ) =>
    (((i : ℤ) - 8) * st.1.1 + ((j : ℤ) - 8) * st.2.1,
     ((i : ℤ) - 8) * st.1.2 + ((j : ℤ) - 8) * st.2.2)))

def algoK (K p s : ℕ) : ℤ × ℤ := ((cands (gstep^[K] (ginit p s))).find? (testB p s)).getD (0, 0)

def bitsVal (l : List Bool) : ℕ := l.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0

def parseNat (l : List Bool) : ℕ × List Bool :=
  let n := (l.takeWhile id).length
  (bitsVal ((l.drop (n+1)).take n), l.drop (2*n+1))

def parsePre (l : List Bool) : ℕ × ℕ := ((parseNat l).1, (parseNat (parseNat l).2).1)

def outCode (a : ℤ × ℤ) : List Bool := intCode a.1 ++ intCode a.2

def Fbal (l : List Bool) : List Bool :=
  outCode (algoK l.length (parsePre l).1 (parsePre l).2)

lemma Qf_nonneg (v : ℤ × ℤ) : 0 ≤ Qf v := by unfold Qf; positivity

lemma Bf_self (v : ℤ × ℤ) : Bf v v = Qf v := by unfold Bf Qf; ring

lemma Qf_reduce_le (b1 b2 : ℤ × ℤ) :
    let ν := (2 * Bf b1 b2 + Qf b1) / (2 * Qf b1)
    Qf (b2.1 - ν * b1.1, b2.2 - ν * b1.2) ≤ Qf b2 := by
  intro ν
  have hexp : Qf (b2.1 - ν * b1.1, b2.2 - ν * b1.2) = Qf b2 - 2*ν*Bf b1 b2 + ν^2 * Qf b1 := by
    unfold Qf Bf; ring
  rw [hexp]
  have hQ := Qf_nonneg b1
  rcases hQ.lt_or_eq with hQ | hQ
  · have h2Q : 0 < 2 * Qf b1 := by linarith
    have hd := Int.mul_ediv_add_emod (2 * Bf b1 b2 + Qf b1) (2 * Qf b1)
    have hr0 := Int.emod_nonneg (2 * Bf b1 b2 + Qf b1) (ne_of_gt h2Q)
    have hr1 := Int.emod_lt_of_pos (2 * Bf b1 b2 + Qf b1) h2Q
    set r := (2 * Bf b1 b2 + Qf b1) % (2 * Qf b1)
    have hν : (2 * Bf b1 b2 + Qf b1) / (2 * Qf b1) = ν := rfl
    rw [hν] at hd

    have key : ν * (ν * Qf b1 - 2 * Bf b1 b2) ≤ 0 := by
      rcases le_or_gt ν 0 with h | h
      · rcases h.lt_or_eq with h | h
        · have : ν * Qf b1 - 2 * Bf b1 b2 ≥ 0 := by nlinarith
          nlinarith
        · rw [h]; simp
      · have : ν * Qf b1 - 2 * Bf b1 b2 ≤ 0 := by nlinarith
        nlinarith
    nlinarith
  · rw [← hQ]
    have : ν = 0 := by simp [ν, ← hQ]
    rw [this]; ring_nf; rfl

lemma gstep_Qf_le (st : (ℤ × ℤ) × (ℤ × ℤ)) (M : ℤ) (h1 : Qf st.1 ≤ M) (h2 : Qf st.2 ≤ M) :
    Qf (gstep st).1 ≤ M ∧ Qf (gstep st).2 ≤ M := by
  have h := Qf_reduce_le st.1 st.2
  simp only at h
  unfold gstep
  simp only
  split_ifs <;> simp only <;> constructor <;> linarith

lemma iterate_Qf_le (st : (ℤ × ℤ) × (ℤ × ℤ)) (M : ℤ) (h1 : Qf st.1 ≤ M) (h2 : Qf st.2 ≤ M)
    (k : ℕ) : Qf (gstep^[k] st).1 ≤ M ∧ Qf (gstep^[k] st).2 ≤ M := by
  induction k with
  | zero => exact ⟨h1, h2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact gstep_Qf_le _ M ih.1 ih.2

lemma abs_le_Qf (v : ℤ × ℤ) : |v.1| ≤ Qf v ∧ |v.2| ≤ Qf v := by
  unfold Qf
  have h2 : |v.2| ≤ v.2^2 := by
    rcases (abs_nonneg v.2).lt_or_eq with h | h
    · have : (1:ℤ) ≤ |v.2| := h
      nlinarith [sq_abs v.2]
    · rw [← h]; positivity
  have h3 : |2*v.1+v.2| ≤ (2*v.1+v.2)^2 := by
    rcases (abs_nonneg (2*v.1+v.2)).lt_or_eq with h | h
    · have : (1:ℤ) ≤ |2*v.1+v.2| := h
      nlinarith [sq_abs (2*v.1+v.2)]
    · rw [← h]; positivity
  have h4 : |2*v.1| ≤ |2*v.1+v.2| + |v.2| := by
    have := abs_sub (2*v.1+v.2) v.2
    simp only [add_sub_cancel_right] at this; exact this
  have h5 : |2*v.1| = 2*|v.1| := by rw [abs_mul]; norm_num
  constructor <;> nlinarith [sq_nonneg v.2, sq_nonneg (2*v.1+v.2), abs_nonneg v.1]

end RamanujanLiftTower136.Tower.BG


namespace RamanujanLiftTower136.Tower.BG

lemma pell_small (x d : ℕ) (hx : x ≤ 65) (hd : d ≤ 15) (h : x*x = 4 + 17*(d*d)) : d = 0 := by
  have key : ∀ x ∈ Finset.range 66, ∀ d ∈ Finset.range 16, x*x = 4 + 17*(d*d) → d = 0 := by decide
  exact key x (Finset.mem_range.2 (by omega)) d (Finset.mem_range.2 (by omega)) h

lemma sq_ne_68p (p : ℕ) (hp : p % 17 = 1) (X : ℤ) : X^2 ≠ 68 * (p : ℤ) := by
  intro h
  have h17 : (17 : ℤ) ∣ X^2 := ⟨4 * p, by rw [h]; ring⟩
  have hpr : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  obtain ⟨k, hk⟩ := hpr.dvd_of_dvd_pow h17
  rw [hk] at h
  have : 17 * k^2 = 4 * (p : ℤ) := by nlinarith
  omega

lemma amgm_lt (u v q : ℤ) (h1 : u^2 < q) (h2 : v^2 < q) : u*v < q := by
  nlinarith [sq_nonneg (u-v)]

lemma abs17_lt (u v q : ℤ) (h1 : 17*u^2 < q) (h2 : 17*v^2 < q) : |17*(u*v)| < q := by
  rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (u+v), sq_nonneg (u-v)]

lemma T_bound (p T A B : ℤ) (hp : 0 < p) (hT : 2*p*T = A - B) (hA0 : 0 < A) (hA : A < 68*p)
    (hB : |B| < 64*p) : |T| < 66 := by
  have h1 := abs_lt.1 hB
  rw [abs_lt]; constructor <;> nlinarith

lemma pell_zero (T d : ℤ) (hT : |T| < 66) (h : T^2 - 17*d^2 = 4) : d = 0 := by
  have hd : |d| ≤ 15 := by
    by_contra hc; push Not at hc
    have h1 : 16^2 ≤ d^2 := by nlinarith [sq_abs d, abs_nonneg d]
    have h2 : T^2 < 66^2 := by nlinarith [sq_abs T, abs_nonneg T]
    nlinarith
  have hT' := abs_lt.1 hT
  have hd' := abs_le.1 hd
  have hx : T.natAbs ≤ 65 := by omega
  have hdd : d.natAbs ≤ 15 := by omega
  have : T.natAbs * T.natAbs = 4 + 17 * (d.natAbs * d.natAbs) := by
    zify; rw [abs_mul_abs_self, abs_mul_abs_self]; linarith
  have := pell_small _ _ hx hdd this
  omega

lemma test_unique (p s : ℕ) (hp : p % 17 = 1)
    (hs : (((s : ℤ))^2 - s - 4) % (p : ℤ) = 0)
    (a b a' b' : ℤ) (h : generatorTest p s (a, b)) (h' : generatorTest p s (a', b')) :
    a = a' ∧ b = b' := by
  obtain ⟨hN, hpos, hsq, hmod⟩ := h
  obtain ⟨hN', hpos', hsq', hmod'⟩ := h'
  simp only at hN hpos hsq hmod hN' hpos' hsq' hmod'
  have hp0 : (0 : ℤ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  have hsq2 : (2*a+b)^2 < 68*(p:ℤ) := lt_of_le_of_ne hsq (sq_ne_68p p hp _)
  have hsq2' : (2*a'+b')^2 < 68*(p:ℤ) := lt_of_le_of_ne hsq' (sq_ne_68p p hp _)
  obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hmod
  obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hmod'
  obtain ⟨k3, hk3⟩ := Int.dvd_of_emod_eq_zero hs
  set C := a'*(a+b) - 4*b*b'
  set E := a*b' - a'*b
  have hC : C = (p:ℤ) * (k2*(a+b) - b'*s*k1 + b*b'*k3) := by
    have : C = (a'+b'*s)*(a+b) - b'*s*(a+b*s) + b*b'*(s^2-s-4) := by simp only [C]; ring
    rw [this, hk1, hk2, hk3]; ring
  have hE : E = (p:ℤ) * (b'*k1 - b*k2) := by
    have : E = b'*(a+b*s) - b*(a'+b'*s) := by simp only [E]; ring
    rw [this, hk1, hk2]; ring
  set c := k2*(a+b) - b'*s*k1 + b*b'*k3
  set d := b'*k1 - b*k2

  have hI1 : C^2 + C*E - 4*E^2 = (a'^2 + a'*b' - 4*b'^2) * (a^2 + a*b - 4*b^2) := by
    simp only [C, E]; ring
  rw [hN, hN', hC, hE] at hI1
  have hnorm : c^2 + c*d - 4*d^2 = 1 := by
    have : (p:ℤ)^2 * (c^2 + c*d - 4*d^2 - 1) = 0 := by linear_combination hI1
    rcases mul_eq_zero.1 this with h | h
    · exfalso; have := pow_pos hp0 2; linarith
    · linarith
  have hI2 : C*a + 4*E*b = a' * (a^2 + a*b - 4*b^2) := by simp only [C, E]; ring
  have hI3 : C*b + E*a + E*b = b' * (a^2 + a*b - 4*b^2) := by simp only [C, E]; ring
  rw [hN, hC, hE] at hI2 hI3
  have ha' : a' = c*a + 4*d*b := by
    have : (p:ℤ) * (c*a + 4*d*b - a') = 0 := by linear_combination hI2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hb' : b' = c*b + d*a + d*b := by
    have : (p:ℤ) * (c*b + d*a + d*b - b') = 0 := by linear_combination hI3
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith

  have hI4 : 2*(2*C + E) = (2*a+b)*(2*a'+b') - 17*(b*b') := by simp only [C, E]; ring
  rw [hC, hE] at hI4
  have h4p : (2*a+b)^2 - 17*b^2 = 4*p := by linear_combination 4*hN
  have h4p' : (2*a'+b')^2 - 17*b'^2 = 4*p := by linear_combination 4*hN'
  have hXX : (2*a+b)*(2*a'+b') < 68*p := amgm_lt _ _ _ hsq2 hsq2'
  have hYY : |17*(b*b')| < 64*p := abs17_lt _ _ _ (by linarith) (by linarith)
  set T := 2*c + d with hTdef
  have hT : 2*p*T = (2*a+b)*(2*a'+b') - 17*(b*b') := by rw [hTdef]; linear_combination hI4
  have hTb : |T| < 66 := T_bound p T _ _ hp0 hT (mul_pos hpos hpos') hXX hYY
  have hpell : T^2 - 17*d^2 = 4 := by simp only [T]; linear_combination 4*hnorm
  have hd0 : d = 0 := pell_zero T d hTb hpell
  rw [hd0] at hnorm ha' hb'
  have hc1 : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linear_combination hnorm
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hc1 with hc | hc
  · rw [hc] at ha' hb'; constructor <;> linarith
  · exfalso
    rw [hc] at ha' hb'
    have : 2*a'+b' = -(2*a+b) := by rw [ha', hb']; ring
    linarith

end RamanujanLiftTower136.Tower.BG


namespace RamanujanLiftTower136.Tower.BG

def inL (p s : ℕ) (v : ℤ × ℤ) : Prop := (p : ℤ) ∣ v.1 + v.2 * s
def det2 (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1
def Inv (p s : ℕ) (st : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  inL p s st.1 ∧ inL p s st.2 ∧ (det2 st.1 st.2 = p ∨ det2 st.1 st.2 = -p)
def reduced (st : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  |2 * Bf st.1 st.2| ≤ Qf st.1 ∧ Qf st.1 ≤ Qf st.2
def nu (st : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ := (2 * Bf st.1 st.2 + Qf st.1) / (2 * Qf st.1)
def red (st : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ := (st.2.1 - nu st * st.1.1, st.2.2 - nu st * st.1.2)

lemma gstep_eq (st : (ℤ × ℤ) × (ℤ × ℤ)) :
    gstep st = if Qf (red st) < Qf st.1 then (red st, st.1) else (st.1, red st) := rfl

lemma Bf_comm (v w : ℤ × ℤ) : Bf v w = Bf w v := by unfold Bf; ring

lemma Qf_red (st : (ℤ × ℤ) × (ℤ × ℤ)) :
    Qf (red st) = Qf st.2 - 2 * nu st * Bf st.1 st.2 + nu st ^ 2 * Qf st.1 := by
  unfold red Qf Bf; ring

lemma Bf_red (st : (ℤ × ℤ) × (ℤ × ℤ)) :
    Bf st.1 (red st) = Bf st.1 st.2 - nu st * Qf st.1 := by
  unfold red Qf Bf; ring

lemma nu_bounds (st : (ℤ × ℤ) × (ℤ × ℤ)) (hQ : 0 < Qf st.1) :
    nu st * (2 * Qf st.1) ≤ 2 * Bf st.1 st.2 + Qf st.1 ∧
    2 * Bf st.1 st.2 + Qf st.1 < (nu st + 1) * (2 * Qf st.1) := by
  have h2 : 0 < 2 * Qf st.1 := by linarith
  exact ⟨Int.ediv_mul_le _ (ne_of_gt h2), Int.lt_ediv_add_one_mul_self _ h2⟩

lemma sizered (st : (ℤ × ℤ) × (ℤ × ℤ)) (hQ : 0 < Qf st.1) :
    |2 * Bf st.1 (red st)| ≤ Qf st.1 := by
  rw [Bf_red]
  obtain ⟨h1, h2⟩ := nu_bounds st hQ
  rw [abs_le]; constructor <;> nlinarith

lemma norm_dvd (p s : ℕ) (hs : (p : ℤ) ∣ (s : ℤ)^2 - s - 4) (v : ℤ × ℤ) (hv : inL p s v) :
    (p : ℤ) ∣ v.1^2 + v.1*v.2 - 4*v.2^2 := by
  have e : v.1^2 + v.1*v.2 - 4*v.2^2 = (v.1 + v.2*s)*(v.1 + v.2 - v.2*s) + v.2^2*((s:ℤ)^2 - s - 4) := by
    ring
  rw [e]; exact dvd_add (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_right hs _)

lemma norm_ne (v : ℤ × ℤ) (hv : v ≠ 0) : v.1^2 + v.1*v.2 - 4*v.2^2 ≠ 0 := by
  intro h
  have h4 : (2*v.1+v.2)^2 = 17*v.2^2 := by linear_combination 4*h
  by_cases hb : v.2 = 0
  · rw [hb] at h4
    have : v.1 = 0 := by nlinarith
    exact hv (Prod.ext this hb)
  · have hq := nonsquare17.out (((2*v.1+v.2 : ℤ) : ℚ) / (v.2 : ℚ))
    apply hq
    have hb' : (v.2 : ℚ) ≠ 0 := by exact_mod_cast hb
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hb')]
    have : (((2*v.1+v.2 : ℤ) : ℚ))^2 = ((17*v.2^2 : ℤ) : ℚ) := by exact_mod_cast h4
    rw [this]; push_cast; ring

lemma Qf_ge (p s : ℕ) (hp : 0 < p) (hs : (p : ℤ) ∣ (s : ℤ)^2 - s - 4) (v : ℤ × ℤ)
    (hv : inL p s v) (hv0 : v ≠ 0) : 4 * (p : ℤ) ≤ Qf v := by
  have hd := norm_dvd p s hs v hv
  have hn := norm_ne v hv0
  set N := v.1^2 + v.1*v.2 - 4*v.2^2 with hN
  have habs : (p : ℤ) ≤ |N| := by
    have := Int.le_of_dvd (abs_pos.2 hn) ((dvd_abs _ _).2 hd)
    exact this
  have h1 : Qf v - 4*N = 34*v.2^2 := by unfold Qf; rw [hN]; ring
  have h2 : Qf v + 4*N = 2*(2*v.1+v.2)^2 := by unfold Qf; rw [hN]; ring
  rcases abs_cases N with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at habs <;> nlinarith [sq_nonneg v.2, sq_nonneg (2*v.1+v.2)]

lemma inv_fst_ne (p s : ℕ) (hp : 0 < p) (st : (ℤ × ℤ) × (ℤ × ℤ)) (h : Inv p s st) : st.1 ≠ 0 := by
  intro h0
  have : det2 st.1 st.2 = 0 := by unfold det2; rw [h0]; simp
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rcases h.2.2 with h' | h' <;> omega

lemma inv_snd_ne (p s : ℕ) (hp : 0 < p) (st : (ℤ × ℤ) × (ℤ × ℤ)) (h : Inv p s st) : st.2 ≠ 0 := by
  intro h0
  have : det2 st.1 st.2 = 0 := by unfold det2; rw [h0]; simp
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  rcases h.2.2 with h' | h' <;> omega

lemma inL_red (p s : ℕ) (st : (ℤ × ℤ) × (ℤ × ℤ)) (h1 : inL p s st.1) (h2 : inL p s st.2) :
    inL p s (red st) := by
  unfold inL red at *
  have e : st.2.1 - nu st * st.1.1 + (st.2.2 - nu st * st.1.2) * s =
      (st.2.1 + st.2.2 * s) - nu st * (st.1.1 + st.1.2 * s) := by ring
  rw [e]; exact dvd_sub h2 (dvd_mul_of_dvd_right h1 _)

lemma det_red (st : (ℤ × ℤ) × (ℤ × ℤ)) : det2 st.1 (red st) = det2 st.1 st.2 := by
  unfold det2 red; ring

lemma Inv_step (p s : ℕ) (st : (ℤ × ℤ) × (ℤ × ℤ)) (h : Inv p s st) : Inv p s (gstep st) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr := inL_red p s st h1 h2
  rw [gstep_eq]
  split_ifs
  · refine ⟨hr, h1, ?_⟩
    have : det2 (red st) st.1 = - det2 st.1 (red st) := by unfold det2; ring
    simp only; rw [this, det_red]; rcases h3 with h3 | h3 <;> [right; left] <;> linarith
  · exact ⟨h1, hr, by simp only; rw [det_red]; exact h3⟩

lemma Inv_iter (p s : ℕ) (st : (ℤ × ℤ) × (ℤ × ℤ)) (h : Inv p s st) (k : ℕ) :
    Inv p s (gstep^[k] st) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact Inv_step p s _ ih

lemma reduced_of_noswap (st : (ℤ × ℤ) × (ℤ × ℤ)) (hQ : 0 < Qf st.1)
    (hn : ¬ Qf (red st) < Qf st.1) : reduced (gstep st) := by
  rw [gstep_eq, if_neg hn]
  exact ⟨sizered st hQ, by simp only; push Not at hn; exact hn⟩

lemma noswap_of_reduced (st : (ℤ × ℤ) × (ℤ × ℤ)) (hQ : 0 < Qf st.1) (hr : reduced st) :
    ¬ Qf (red st) < Qf st.1 := by
  obtain ⟨h1, h2⟩ := hr
  obtain ⟨n1, n2⟩ := nu_bounds st hQ
  have hlo : -1 ≤ nu st := by
    by_contra h; push Not at h
    have : nu st ≤ -2 := by omega
    rw [abs_le] at h1; nlinarith
  have hhi : nu st ≤ 1 := by
    by_contra h; push Not at h
    have : 2 ≤ nu st := by omega
    rw [abs_le] at h1; nlinarith
  rw [Qf_red]
  rw [abs_le] at h1
  have : nu st = -1 ∨ nu st = 0 ∨ nu st = 1 := by omega
  rcases this with h | h | h <;> rw [h] <;> push Not <;> nlinarith

lemma reduced_step (st : (ℤ × ℤ) × (ℤ × ℤ)) (hQ : 0 < Qf st.1) (hr : reduced st) :
    reduced (gstep st) := reduced_of_noswap st hQ (noswap_of_reduced st hQ hr)

lemma double_swap (u v : ℤ × ℤ) (hQ : 0 < Qf u) (hB : |2 * Bf u v| ≤ Qf v) (huv : Qf u < Qf v)
    (hsw : Qf (red (u, v)) < Qf u) : 3 * Qf u ≤ Qf v := by
  by_contra hc; push Not at hc
  obtain ⟨n1, n2⟩ := nu_bounds (u, v) hQ
  simp only at n1 n2
  have hred := Qf_red (u, v)
  simp only at hred
  rw [abs_le] at hB
  have hlo : -1 ≤ nu (u, v) := by
    by_contra h; push Not at h
    have : nu (u, v) ≤ -2 := by omega
    nlinarith
  have hhi : nu (u, v) ≤ 1 := by
    by_contra h; push Not at h
    have : 2 ≤ nu (u, v) := by omega
    nlinarith
  have : nu (u, v) = -1 ∨ nu (u, v) = 0 ∨ nu (u, v) = 1 := by omega
  rcases this with h | h | h <;> rw [h] at hred <;> nlinarith

end RamanujanLiftTower136.Tower.BG


namespace RamanujanLiftTower136.Tower.BG

section
variable (p s : ℕ) (hp : 0 < p) (hs : (p : ℤ) ∣ (s : ℤ)^2 - s - 4)
include hp hs

lemma Qf_pos_of_inv (st : (ℤ × ℤ) × (ℤ × ℤ)) (h : Inv p s st) : 4 * (p:ℤ) ≤ Qf st.1 :=
  Qf_ge p s hp hs st.1 h.1 (inv_fst_ne p s hp st h)

lemma reduced_persist (st : (ℤ × ℤ) × (ℤ × ℤ)) (h : Inv p s st) (hr : reduced st) (k : ℕ) :
    reduced (gstep^[k] st) := by
  induction k with
  | zero => exact hr
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hI := Inv_iter p s st h k
    have hQ : 0 < Qf (gstep^[k] st).1 := by
      have := Qf_pos_of_inv p s hp hs _ hI; have hp' : (0:ℤ) < p := by exact_mod_cast hp
      linarith
    exact reduced_step _ hQ ih

lemma reduced_after (K : ℕ) (hK : Nat.size p + 1 ≤ K) :
    reduced (gstep^[K] (ginit p s)) := by
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have hI0 : Inv p s (ginit p s) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold inL ginit; simp
    · unfold inL ginit; simp
    · left; unfold det2 ginit; simp
  set st : ℕ → (ℤ × ℤ) × (ℤ × ℤ) := fun k => gstep^[k] (ginit p s) with hst
  have hIk : ∀ k, Inv p s (st k) := fun k => Inv_iter p s _ hI0 k
  have hQk : ∀ k, 4 * (p:ℤ) ≤ Qf (st k).1 := fun k => Qf_pos_of_inv p s hp hs _ (hIk k)
  have hQpos : ∀ k, 0 < Qf (st k).1 := fun k => by linarith [hQk k]
  have hsucc : ∀ k, st (k+1) = gstep (st k) := fun k => by
    simp only [hst]; rw [Function.iterate_succ_apply']
  by_contra hnot

  have hsw : ∀ k < K, Qf (red (st k)) < Qf (st k).1 := by
    intro k hk
    by_contra hn
    have hr : reduced (st (k+1)) := by rw [hsucc]; exact reduced_of_noswap _ (hQpos k) hn
    have := reduced_persist p s hp hs (st (k+1)) (hIk _) hr (K - (k+1))
    apply hnot
    have e : gstep^[K - (k+1)] (st (k+1)) = gstep^[K] (ginit p s) := by
      simp only [hst]; rw [← Function.iterate_add_apply]; congr 1; omega
    rw [← e]; exact this

  have hshape : ∀ k < K, (st (k+1)).1 = red (st k) ∧ (st (k+1)).2 = (st k).1 := by
    intro k hk
    rw [hsucc, gstep_eq, if_pos (hsw k hk)]; exact ⟨rfl, rfl⟩
  have hshrink : ∀ j, j + 1 < K → 3 * Qf (st (j+1)).1 ≤ Qf (st j).1 := by
    intro j hj
    obtain ⟨e1, e2⟩ := hshape j (by omega)
    have hB : |2 * Bf (st (j+1)).1 (st (j+1)).2| ≤ Qf (st (j+1)).2 := by
      rw [e1, e2, Bf_comm]; exact sizered _ (hQpos j)
    have huv : Qf (st (j+1)).1 < Qf (st (j+1)).2 := by rw [e1, e2]; exact hsw j (by omega)
    have hsw2 := hsw (j+1) hj
    have := double_swap (st (j+1)).1 (st (j+1)).2 (hQpos _) hB huv hsw2
    rwa [e2] at this
  have hpow : ∀ j, j + 1 ≤ K → 3^j * Qf (st j).1 ≤ Qf (st 0).1 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hshrink j (by omega)
      have h2 := ih (by omega)
      calc (3:ℤ)^(j+1) * Qf (st (j+1)).1 = 3^j * (3 * Qf (st (j+1)).1) := by ring
        _ ≤ 3^j * Qf (st j).1 := by gcongr
        _ ≤ _ := h2
  have h0 : Qf (st 0).1 = 4 * (p:ℤ)^2 := by simp only [hst]; unfold ginit Qf; simp; ring
  have hfin := hpow (K-1) (by omega)
  rw [h0] at hfin
  have hlow := hQk (K-1)
  have h3 : (3:ℤ)^(K-1) * (4 * p) ≤ 4 * (p:ℤ)^2 := by
    calc (3:ℤ)^(K-1) * (4 * p) ≤ 3^(K-1) * Qf (st (K-1)).1 := by gcongr
      _ ≤ _ := hfin
  have h4 : (3:ℤ)^(K-1) ≤ p := by nlinarith [pow_pos (by norm_num : (0:ℤ) < 3) (K-1)]
  have h5 : p < 2^(Nat.size p) := Nat.lt_size_self p
  have h6 : (2:ℕ)^(Nat.size p) ≤ 3^(K-1) :=
    (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h7 : (p:ℤ) < 3^(K-1) := by exact_mod_cast lt_of_lt_of_le h5 h6
  linarith
end

lemma reduced_lower (Q1 Q2 B m n : ℤ) (h1 : |2*B| ≤ Q1) (h2 : Q1 ≤ Q2) (h0 : 0 ≤ Q1) :
    (m^2 + n^2) * Q1 ≤ 2 * (m^2 * Q1 + 2*m*n*B + n^2 * Q2) := by
  rw [abs_le] at h1
  have hn2 : n^2 * Q1 ≤ n^2 * Q2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg n)
  rcases le_total 0 (m*n) with h | h
  · have : -(m*n) * Q1 ≤ m*n*(2*B) := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (m-n)) h0]
  · have : m*n * Q1 ≤ m*n*(2*B) := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (m+n)) h0]

lemma Qf_comb (u v : ℤ × ℤ) (m n : ℤ) :
    Qf (m*u.1 + n*v.1, m*u.2 + n*v.2) = m^2 * Qf u + 2*m*n*Bf u v + n^2 * Qf v := by
  unfold Qf Bf; ring

lemma mem_cands (st : (ℤ × ℤ) × (ℤ × ℤ)) (m n : ℤ) (hm : |m| ≤ 8) (hn : |n| ≤ 8) :
    (m*st.1.1 + n*st.2.1, m*st.1.2 + n*st.2.2) ∈ cands st := by
  rw [abs_le] at hm hn
  unfold cands
  rw [List.mem_flatMap]
  have hi : (m+8).toNat < 17 := by omega
  have hj : (n+8).toNat < 17 := by omega
  refine ⟨(m+8).toNat, List.mem_range.2 hi, ?_⟩
  rw [List.mem_map]
  refine ⟨(n+8).toNat, List.mem_range.2 hj, ?_⟩
  have e1 : (((m+8).toNat : ℕ) : ℤ) - 8 = m := by rw [Int.toNat_of_nonneg (by omega)]; ring
  have e2 : (((n+8).toNat : ℕ) : ℤ) - 8 = n := by rw [Int.toNat_of_nonneg (by omega)]; ring
  rw [e1, e2]

lemma test_iff (p s : ℕ) (v : ℤ × ℤ) : testB p s v = true ↔ generatorTest p s v := by
  unfold testB generatorTest
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

lemma sol_mem_cands (p s : ℕ) (hp : 0 < p) (hs : (p : ℤ) ∣ (s : ℤ)^2 - s - 4)
    (st : (ℤ × ℤ) × (ℤ × ℤ)) (hI : Inv p s st) (hr : reduced st) (g : ℤ × ℤ)
    (hg : generatorTest p s g) : g ∈ cands st := by
  obtain ⟨hN, hpos, hsq, hmod⟩ := hg
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have hgL : inL p s g := Int.dvd_of_emod_eq_zero hmod
  obtain ⟨h1, h2, hD⟩ := hI
  have hdvd : ∀ v w : ℤ × ℤ, inL p s v → inL p s w → (p:ℤ) ∣ det2 v w := by
    intro v w hv hw
    have e : det2 v w = (v.1 + v.2*s)*w.2 - v.2*(w.1 + w.2*s) := by unfold det2; ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_right hw _)
  set D := det2 st.1 st.2 with hDdef
  have hDdvd : ∀ x : ℤ, (p:ℤ) ∣ x → D ∣ x := by
    intro x hx; rcases hD with h | h <;> rw [h]
    · exact hx
    · exact (neg_dvd).2 hx
  have hD0 : D ≠ 0 := by rcases hD with h | h <;> rw [h] <;> omega
  obtain ⟨m, hm⟩ := hDdvd _ (hdvd g st.2 hgL h2)
  obtain ⟨n, hn⟩ := hDdvd _ (hdvd st.1 g h1 hgL)
  have hg1 : g.1 = m*st.1.1 + n*st.2.1 := by
    have e : D * g.1 = det2 g st.2 * st.1.1 + det2 st.1 g * st.2.1 := by
      rw [hDdef]; unfold det2; ring
    rw [hm, hn] at e
    have : D * (g.1 - (m*st.1.1 + n*st.2.1)) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD0
    · linarith
  have hg2 : g.2 = m*st.1.2 + n*st.2.2 := by
    have e : D * g.2 = det2 g st.2 * st.1.2 + det2 st.1 g * st.2.2 := by
      rw [hDdef]; unfold det2; ring
    rw [hm, hn] at e
    have : D * (g.2 - (m*st.1.2 + n*st.2.2)) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hD0
    · linarith
  have hgeq : g = (m*st.1.1 + n*st.2.1, m*st.1.2 + n*st.2.2) := Prod.ext hg1 hg2
  have hQg : Qf g ≤ 132 * p := by
    unfold Qf; nlinarith
  have hQ1 : 4 * (p:ℤ) ≤ Qf st.1 := Qf_ge p s hp hs st.1 h1 (inv_fst_ne p s hp st ⟨h1, h2, hD⟩)
  have hlow := reduced_lower (Qf st.1) (Qf st.2) (Bf st.1 st.2) m n hr.1 hr.2 (by linarith)
  rw [← Qf_comb, ← hgeq] at hlow
  have hmn : m^2 + n^2 ≤ 66 := by
    by_contra hc; push Not at hc
    have : 67 * (4 * (p:ℤ)) ≤ (m^2 + n^2) * Qf st.1 := by
      have : (67:ℤ) ≤ m^2 + n^2 := by omega
      exact mul_le_mul this hQ1 (by linarith) (by positivity)
    linarith
  have hm8 : |m| ≤ 8 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg n]
  have hn8 : |n| ≤ 8 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg m]
  rw [hgeq]; exact mem_cands st m n hm8 hn8

end RamanujanLiftTower136.Tower.BG


namespace RamanujanLiftTower136.Tower.BG

theorem algo_correct (p : ℕ) (hp : admissible p) (K : ℕ) (hK : Nat.size p + 1 ≤ K) :
    algoK K p (smallerRoot p) = balancedCoordinates p (smallerRoot p) := by
  set s := smallerRoot p with hsdef
  have hp0 : 0 < p := hp.1.pos
  have hp17 : p % 17 = 1 := hp.2
  have hsm := (smallerRoot_spec p hp).2
  have hs : (p : ℤ) ∣ (s : ℤ)^2 - s - 4 := Int.dvd_of_emod_eq_zero hsm
  have hI0 : Inv p s (ginit p s) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold inL ginit; simp
    · unfold inL ginit; simp
    · left; unfold det2 ginit; simp
  set st := gstep^[K] (ginit p s) with hst
  have hI : Inv p s st := Inv_iter p s _ hI0 K
  have hr : reduced st := reduced_after p s hp0 hs K hK
  set g := balancedCoordinates p s with hg
  have hgt : generatorTest p s g := balancedCoordinates_spec p hp
  have hmem : g ∈ cands st := sol_mem_cands p s hp0 hs st hI hr g hgt
  unfold algoK
  rw [← hst]
  cases hf : (cands st).find? (testB p s) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf g hmem
    exact this ((test_iff p s g).2 hgt)
  | some c =>
    have hc : testB p s c = true := List.find?_some hf
    have hct := (test_iff p s c).1 hc
    simp only [Option.getD_some]
    have := test_unique p s hp17 hsm c.1 c.2 g.1 g.2 hct hgt
    exact Prod.ext this.1 this.2

end RamanujanLiftTower136.Tower.BG


namespace RamanujanLiftTower136.Tower.BG

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma takeWhile_len (l : List Bool) : (l.takeWhile id).length = l.idxOf false := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih]

lemma bitsVal_eq (l : List Bool) : bitsVal l = ofBits l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [bitsVal, ofBits, List.foldr_cons] at ih ⊢
    rw [ih]; cases b <;> simp [Nat.bit] <;> ring

def pnVal (l : List Bool) : ℕ := ofBits ((l.drop (l.idxOf false + 1)).take (l.idxOf false))
def pnRest (l : List Bool) : List Bool := l.drop (2 * l.idxOf false + 1)

lemma parseNat_eq (l : List Bool) : parseNat l = (pnVal l, pnRest l) := by
  simp only [parseNat, pnVal, pnRest, takeWhile_len, bitsVal_eq]

theorem pnVal_pt : ComputableTidilyInPolyTime pnVal encBits encNat := by
  unfold pnVal; fun_prop

theorem pnRest_pt : ComputableTidilyInPolyTime pnRest encBits encBits := by
  unfold pnRest; fun_prop

lemma parsePre_eq (l : List Bool) : parsePre l = (pnVal l, pnVal (pnRest l)) := by
  simp only [parsePre, parseNat_eq]

theorem parsePre_pt : ComputableTidilyInPolyTime parsePre encBits (encPair encNat encNat) := by
  have h : ComputableTidilyInPolyTime (fun l => (pnVal l, pnVal (pnRest l))) encBits
      (encPair encNat encNat) := pnVal_pt.prod (pnVal_pt.comp pnRest_pt)
  rw [show parsePre = _ from funext parsePre_eq]; exact h

lemma size_eq_log (x : ℕ) (hx : x ≠ 0) : Nat.size x = Nat.log 2 x + 1 := by
  apply le_antisymm
  · exact Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) x)
  · exact Nat.succ_le_of_lt (Nat.lt_size.2 (Nat.pow_log_le_self 2 hx))

lemma bits_bitLength (x : ℕ) : bits (bitLength x) x = if x = 0 then [false] else x.bits := by
  split_ifs with hx
  · subst hx; decide
  · apply List.ext_getElem
    · simp [bits, bitLength, Nat.size_eq_bits_len, size_eq_log x hx]
    · intro i h1 h2
      simp only [bits, List.getElem_ofFn]
      rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_inth, List.getI_eq_getElem _ h2]

def natCode' (n : ℕ) : List Bool :=
  List.replicate (Nat.log 2 n + 1) true ++ [false] ++ (if n = 0 then [false] else n.bits)

lemma natCode_eq (n : ℕ) : natCode n = natCode' n := by
  unfold natCode natCode'; rw [bits_bitLength]; rfl

theorem natCode'_pt : ComputableTidilyInPolyTime natCode' encNat encBits := by
  unfold natCode'; fun_prop

def intCode' (a : ℤ) : List Bool := decide (a < 0) :: natCode' a.natAbs

theorem intCode'_pt : ComputableTidilyInPolyTime intCode' encIntBin encBits := by
  unfold intCode'
  exact bitsCons intBin_isNeg (natCode'_pt.comp intBin_natAbs)

theorem outCode_pt : ComputableTidilyInPolyTime outCode (encPair encIntBin encIntBin) encBits := by
  have h : ComputableTidilyInPolyTime
      (fun a : ℤ × ℤ => intCode' a.1 ++ intCode' a.2) (encPair encIntBin encIntBin) encBits :=
    bitsAppend (intCode'_pt.comp (fst _ _)) (intCode'_pt.comp (snd _ _))
  convert h using 2 with a
  simp only [outCode, intCode, intCode', natCode_eq]

theorem intDiv_t : ComputableTidilyInPolyTime (fun p : ℤ × ℤ => p.1 / p.2)
    (encPair encIntBin encIntBin) encIntBin := ComputableInPolyTime.intBin_div.tidy

theorem intMod_t : ComputableTidilyInPolyTime (fun p : ℤ × ℤ => p.1 % p.2)
    (encPair encIntBin encIntBin) encIntBin := ComputableInPolyTime.intBin_mod.tidy

@[fun_prop] theorem intDiv_t' {γ : Type} {encIn : γ ↪ List Bool} {x y : γ → ℤ}
    (hx : ComputableTidilyInPolyTime x encIn encIntBin)
    (hy : ComputableTidilyInPolyTime y encIn encIntBin) :
    ComputableTidilyInPolyTime (fun a => x a / y a) encIn encIntBin := intDiv_t.comp (hx.prod hy)

@[fun_prop] theorem intMod_t' {γ : Type} {encIn : γ ↪ List Bool} {x y : γ → ℤ}
    (hx : ComputableTidilyInPolyTime x encIn encIntBin)
    (hy : ComputableTidilyInPolyTime y encIn encIntBin) :
    ComputableTidilyInPolyTime (fun a => x a % y a) encIn encIntBin := intMod_t.comp (hx.prod hy)

abbrev encV : ℤ × ℤ ↪ List Bool := encPair encIntBin encIntBin
abbrev encSt : (ℤ × ℤ) × (ℤ × ℤ) ↪ List Bool := encPair encV encV

lemma Qf_eq (v : ℤ × ℤ) : Qf v = (2*v.1+v.2)*(2*v.1+v.2) + 17*(v.2*v.2) := by unfold Qf; ring

theorem Qf_pt : ComputableTidilyInPolyTime Qf encV encIntBin := by
  have h : ComputableTidilyInPolyTime (fun v : ℤ × ℤ => (2*v.1+v.2)*(2*v.1+v.2) + 17*(v.2*v.2))
      encV encIntBin := by fun_prop
  rw [show Qf = _ from funext Qf_eq]; exact h

@[fun_prop] theorem Qf_pt' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → ℤ × ℤ}
    (hx : ComputableTidilyInPolyTime x encIn encV) :
    ComputableTidilyInPolyTime (fun a => Qf (x a)) encIn encIntBin := Qf_pt.comp hx

def lin (v : ℤ × ℤ) : ℤ := 2*v.1+v.2
theorem lin_pt : ComputableTidilyInPolyTime lin encV encIntBin := by unfold lin; fun_prop
@[fun_prop] theorem lin_pt' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → ℤ × ℤ}
    (hx : ComputableTidilyInPolyTime x encIn encV) :
    ComputableTidilyInPolyTime (fun a => lin (x a)) encIn encIntBin := lin_pt.comp hx

theorem Bf_pt : ComputableTidilyInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => Bf p.1 p.2) encSt encIntBin := by
  have h1 : ComputableTidilyInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => lin p.1 * lin p.2)
    encSt encIntBin := intBin_mul.comp ((lin_pt.comp (fst _ _)).prod (lin_pt.comp (snd _ _)))
  have h2 : ComputableTidilyInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.2 * p.2.2)
    encSt encIntBin := intBin_mul.comp (((snd _ _).comp (fst _ _)).prod ((snd _ _).comp (snd _ _)))
  have h3 : ComputableTidilyInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => 17 * (p.1.2 * p.2.2))
    encSt encIntBin := intBin_mul.comp ((const (encIn := encSt) (encMid := encIntBin) (17:ℤ)).prod h2)
  have h := intBin_add.comp (h1.prod h3)
  exact h

@[fun_prop] theorem Bf_pt' {γ : Type} {encIn : γ ↪ List Bool} {x y : γ → ℤ × ℤ}
    (hx : ComputableTidilyInPolyTime x encIn encV) (hy : ComputableTidilyInPolyTime y encIn encV) :
    ComputableTidilyInPolyTime (fun a => Bf (x a) (y a)) encIn encIntBin := by
  have h := Bf_pt.comp (hx.prod hy)
  exact h

def gnu (st : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ := (2 * Bf st.1 st.2 + Qf st.1) / (2 * Qf st.1)
def gw (st : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ := (st.2.1 - gnu st * st.1.1, st.2.2 - gnu st * st.1.2)

theorem gnu_pt : ComputableTidilyInPolyTime gnu encSt encIntBin := by
  have hB := Bf_pt
  have hQ : ComputableTidilyInPolyTime (fun st : (ℤ × ℤ) × (ℤ × ℤ) => Qf st.1) encSt encIntBin :=
    Qf_pt.comp (fst _ _)
  have h2 := const (encIn := encSt) (encMid := encIntBin) (2:ℤ)
  exact intDiv_t.comp ((intBin_add.comp ((intBin_mul.comp (h2.prod hB)).prod hQ)).prod
    (intBin_mul.comp (h2.prod hQ)))
@[fun_prop] theorem gnu_pt' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → (ℤ × ℤ) × (ℤ × ℤ)}
    (hx : ComputableTidilyInPolyTime x encIn encSt) :
    ComputableTidilyInPolyTime (fun a => gnu (x a)) encIn encIntBin := gnu_pt.comp hx

theorem gw_pt : ComputableTidilyInPolyTime gw encSt encV := by unfold gw; fun_prop
@[fun_prop] theorem gw_pt' {γ : Type} {encIn : γ ↪ List Bool} {x : γ → (ℤ × ℤ) × (ℤ × ℤ)}
    (hx : ComputableTidilyInPolyTime x encIn encSt) :
    ComputableTidilyInPolyTime (fun a => gw (x a)) encIn encV := gw_pt.comp hx

lemma gstep_eq_P (st : (ℤ × ℤ) × (ℤ × ℤ)) :
    gstep st = if Qf (gw st) < Qf st.1 then (gw st, st.1) else (st.1, gw st) := rfl

theorem gstep_pt : ComputableTidilyInPolyTime gstep encSt encSt := by
  have h : ComputableTidilyInPolyTime
      (fun st : (ℤ × ℤ) × (ℤ × ℤ) => if Qf (gw st) < Qf st.1 then (gw st, st.1) else (st.1, gw st))
      encSt encSt := by fun_prop
  rw [show gstep = _ from funext gstep_eq_P]; exact h

def coefL : List ℤ := (List.range 17).map (fun i => (i : ℤ) - 8)

def comb (st : (ℤ × ℤ) × (ℤ × ℤ)) (m n : ℤ) : ℤ × ℤ :=
  (m * st.1.1 + n * st.2.1, m * st.1.2 + n * st.2.2)

lemma cands_eq (st : (ℤ × ℤ) × (ℤ × ℤ)) :
    cands st = coefL.flatMap (fun m => coefL.map (fun n => comb st m n)) := by
  simp only [cands, coefL, comb, List.flatMap_map, List.map_map]
  rfl

theorem comb_pt : ComputableTidilyInPolyTime (fun q : ((ℤ × ℤ) × (ℤ × ℤ)) × ℤ × ℤ => comb q.1 q.2.1 q.2.2)
    (encPair encSt encV) encV := by
  unfold comb; fun_prop

theorem cands_pt : ComputableTidilyInPolyTime cands encSt (encList encV) := by
  have hc : ComputableTidilyInPolyTime (fun _ : (ℤ × ℤ) × (ℤ × ℤ) => coefL) encSt (encList encIntBin) :=
    const _
  have hinner : ComputableTidilyInPolyTime
      (fun q : ((ℤ × ℤ) × (ℤ × ℤ)) × ℤ => coefL.map (fun n => comb q.1 q.2 n))
      (encPair encSt encIntBin) (encList encV) := by
    refine mapWithInput (encA := encIntBin) (const (encMid := encList encIntBin) _) ?_
    have h := comb_pt.comp (((fst encSt encIntBin).comp (fst (encPair encSt encIntBin) encIntBin)).prod
      (((snd encSt encIntBin).comp (fst (encPair encSt encIntBin) encIntBin)).prod
        (snd (encPair encSt encIntBin) encIntBin)))
    exact h
  have h := flatMapWithInput (f := fun st m => coefL.map (fun n => comb st m n)) hc hinner
  rw [show cands = _ from funext cands_eq]; exact h

lemma testB_eq (p s : ℕ) (v : ℤ × ℤ) : testB p s v =
    (decide (v.1*v.1 + v.1*v.2 - 4*(v.2*v.2) = (p : ℤ)) && decide (0 < 2*v.1+v.2) &&
     decide ((2*v.1+v.2)*(2*v.1+v.2) ≤ 68*(p : ℤ)) && decide ((v.1 + v.2*(s : ℤ)) % (p : ℤ) = 0)) := by
  simp only [testB, sq]

abbrev encPS : ℕ × ℕ ↪ List Bool := encPair encNat encNat

theorem testB_pt : ComputableTidilyInPolyTime (fun q : (ℕ × ℕ) × (ℤ × ℤ) => testB q.1.1 q.1.2 q.2)
    (encPair encPS encV) encBool := by
  have h : ComputableTidilyInPolyTime (fun q : (ℕ × ℕ) × (ℤ × ℤ) =>
      (decide (q.2.1*q.2.1 + q.2.1*q.2.2 - 4*(q.2.2*q.2.2) = (q.1.1 : ℤ)) && decide (0 < 2*q.2.1+q.2.2) &&
       decide ((2*q.2.1+q.2.2)*(2*q.2.1+q.2.2) ≤ 68*(q.1.1 : ℤ)) &&
       decide ((q.2.1 + q.2.2*(q.1.2 : ℤ)) % (q.1.1 : ℤ) = 0))) (encPair encPS encV) encBool := by
    fun_prop
  convert h using 2 with q
  exact testB_eq _ _ _

def initL (l : List Bool) : (ℤ × ℤ) × (ℤ × ℤ) := ginit (parsePre l).1 (parsePre l).2

theorem ginit_pt : ComputableTidilyInPolyTime (fun q : ℕ × ℕ => ginit q.1 q.2) encPS encSt := by
  unfold ginit; fun_prop

theorem initL_pt : ComputableTidilyInPolyTime initL encBits encSt := by
  have h := ginit_pt.comp parsePre_pt
  exact h

lemma ofBits_lt (w : List Bool) : ofBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [ofBits]
  | cons b w ih =>
    simp only [ofBits, List.foldr_cons, List.length_cons] at ih ⊢
    cases b <;> simp [Nat.bit] <;> omega

lemma pnVal_lt (l : List Bool) : pnVal l < 2 ^ l.length := by
  unfold pnVal
  refine lt_of_lt_of_le (ofBits_lt _) (Nat.pow_le_pow_right (by norm_num) ?_)
  simp only [List.length_take, List.length_drop]; omega

lemma parse_lt (l : List Bool) : (parsePre l).1 < 2 ^ l.length ∧ (parsePre l).2 < 2 ^ l.length := by
  rw [parsePre_eq]
  refine ⟨pnVal_lt l, lt_of_lt_of_le (pnVal_lt _) (Nat.pow_le_pow_right (by norm_num) ?_)⟩
  simp [pnRest]

def Mb (l : List Bool) : ℤ := max (Qf (initL l).1) (Qf (initL l).2)

lemma Mb_lt (l : List Bool) : Mb l < 2 ^ (2 * l.length + 5) := by
  obtain ⟨h1, h2⟩ := parse_lt l
  have e : (2:ℤ) ^ (2 * l.length + 5) = 32 * ((2:ℤ) ^ l.length) ^ 2 := by ring
  have h1' : ((parsePre l).1 : ℤ) < 2 ^ l.length := by exact_mod_cast h1
  have h2' : ((parsePre l).2 : ℤ) < 2 ^ l.length := by exact_mod_cast h2
  have h0 : (1:ℤ) ≤ 2 ^ l.length := one_le_pow₀ (by norm_num)
  have hp0 : (0:ℤ) ≤ (parsePre l).1 := by positivity
  have hs0 : (0:ℤ) ≤ (parsePre l).2 := by positivity
  unfold Mb initL ginit Qf
  simp only
  rw [e]
  apply max_lt <;> nlinarith

lemma encIntBin_len (z : ℤ) (k : ℕ) (h : |z| < 2 ^ k) : (encIntBin z).length ≤ k + 1 := by
  rw [encIntBin_apply, List.length_cons, Nat.size_eq_bits_len]
  have : z.natAbs < 2 ^ k := by
    zify; exact h
  have := Nat.size_le.2 this
  omega

lemma encSt_len (st : (ℤ × ℤ) × (ℤ × ℤ)) (k : ℕ) (h1 : |st.1.1| < 2 ^ k) (h2 : |st.1.2| < 2 ^ k)
    (h3 : |st.2.1| < 2 ^ k) (h4 : |st.2.2| < 2 ^ k) : (encSt st).length ≤ 9 * k + 13 := by
  have a1 := encIntBin_len _ k h1
  have a2 := encIntBin_len _ k h2
  have a3 := encIntBin_len _ k h3
  have a4 := encIntBin_len _ k h4
  simp only [encSt, encV, length_encPair]
  omega

theorem loop_pt : ComputableTidilyInPolyTime (fun l : List Bool => gstep^[l.length] (initL l))
    encBits encSt := by
  refine (iterate_spec (count := fun l : List Bool => l.length) (init := initL) (step := gstep)
    length_bits initL_pt gstep_pt
    (fun l _ st => Qf st.1 ≤ Mb l ∧ Qf st.2 ≤ Mb l)
    (fun l => ⟨le_max_left _ _, le_max_right _ _⟩)
    (fun l _ st _ h => gstep_Qf_le st (Mb l) h.1 h.2)
    (size := fun l => 18 * l.length + 58) ?_ ?_).1
  · refine PolyBounded.of_forall_le 58 1 (fun l => ?_)
    simp only [encBits, Function.Embedding.refl_apply, pow_one]
    show 18 * l.length + 58 ≤ 58 * (l.length + 1)
    omega
  · intro l i st _ h
    have hM := Mb_lt l
    have b1 := abs_le_Qf st.1
    have b2 := abs_le_Qf st.2
    have := encSt_len st (2 * l.length + 5) (by linarith [b1.1]) (by linarith [b1.2])
      (by linarith [b2.1]) (by linarith [b2.2])
    omega

theorem algo_pt : ComputableTidilyInPolyTime
    (fun l : List Bool => algoK l.length (parsePre l).1 (parsePre l).2) encBits encV := by
  have hlist : ComputableTidilyInPolyTime (fun l : List Bool => cands (gstep^[l.length] (initL l)))
      encBits (encList encV) := by
    have h := cands_pt.comp loop_pt
    exact h
  have htest : ComputableTidilyInPolyTime
      (fun q : List Bool × (ℤ × ℤ) => testB (parsePre q.1).1 (parsePre q.1).2 q.2)
      (encPair encBits encV) encBool := by
    have h := testB_pt.comp ((parsePre_pt.comp (fst encBits encV)).prod (snd encBits encV))
    exact h
  have hfind := findWithInput (test := fun l v => testB (parsePre l).1 (parsePre l).2 v) hlist htest
  have h := optionGetDWithInput hfind (const (encMid := encV) ((0, 0) : ℤ × ℤ))
  exact h

theorem Fbal_pt : ComputableTidilyInPolyTime Fbal encBits encBits := by
  have h := outCode_pt.comp algo_pt
  exact h

theorem Fbal_polytime : Turing.MultiTapeTM.ComputableInPolyTime Fbal encBits encBits :=
  Fbal_pt.computableInPolyTime

lemma bits_succ (n x : ℕ) : bits (n+1) x = decide (x % 2 = 1) :: bits n (x / 2) := by
  simp only [bits, List.ofFn_succ, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn]
  congr 2
  rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

lemma bitsVal_bits (n x : ℕ) : bitsVal (bits n x) = x % 2 ^ n := by
  induction n generalizing x with
  | zero => simp [bits, bitsVal, Nat.mod_one]
  | succ n ih =>
    rw [bits_succ]
    have h := ih (x / 2)
    simp only [bitsVal, List.foldr_cons] at h ⊢
    rw [h]
    have hm : x % (2 ^ (n+1)) = x % 2 + 2 * (x / 2 % 2 ^ n) := by
      rw [pow_succ, mul_comm, Nat.mod_mul]
    rw [hm]
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h0 <;> simp [h0]

lemma bits_length (n x : ℕ) : (bits n x).length = n := by simp [bits]

lemma natCode_split (x : ℕ) (rest : List Bool) : natCode x ++ rest =
    (List.replicate (bitLength x) true ++ [false]) ++ (bits (bitLength x) x ++ rest) := by
  simp [natCode]

lemma parseNat_natCode (x : ℕ) (rest : List Bool) : parseNat (natCode x ++ rest) = (x, rest) := by
  have hn : ((natCode x ++ rest).takeWhile id).length = bitLength x := by
    simp only [natCode, List.append_assoc, List.singleton_append]
    rw [List.takeWhile_append_of_pos (by simp)]
    simp
  have hx : x < 2 ^ bitLength x := Nat.lt_pow_succ_log_self (by norm_num) x
  have hl : (List.replicate (bitLength x) true ++ [false]).length = bitLength x + 1 := by simp
  have hd : (natCode x ++ rest).drop (bitLength x + 1) = bits (bitLength x) x ++ rest := by
    rw [natCode_split, ← hl, List.drop_left]
  simp only [parseNat, hn]
  refine Prod.ext ?_ ?_
  · show bitsVal (((natCode x ++ rest).drop (bitLength x + 1)).take (bitLength x)) = x
    rw [hd, List.take_left' (bits_length _ _), bitsVal_bits, Nat.mod_eq_of_lt hx]
  · show (natCode x ++ rest).drop (2 * bitLength x + 1) = rest
    rw [show 2 * bitLength x + 1 = (bitLength x + 1) + bitLength x by ring, ← List.drop_drop, hd,
      List.drop_left' (bits_length _ _)]

theorem parsePre_encodePre (p : PreInput) : parsePre (encodePre p) = (p.val, smallerRoot p.val) := by
  unfold parsePre encodePre
  rw [parseNat_natCode]
  have := parseNat_natCode (smallerRoot p.val) []
  rw [List.append_nil] at this
  simp [this]

theorem size_le_length (p : PreInput) : Nat.size p.val + 1 ≤ (encodePre p).length := by
  have h1 : Nat.size p.val ≤ bitLength p.val :=
    Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) _)
  simp only [encodePre, natCode, List.length_append, List.length_replicate, bits_length,
    List.length_singleton]
  omega

end RamanujanLiftTower136.Tower.BG


namespace RamanujanLiftTower136.Tower.BG
open Turing Turing.MultiTapeTM

lemma Fbal_encodePre (p : PreInput) : Fbal (encodePre p) = balancedAnswer p := by
  unfold Fbal
  rw [parsePre_encodePre]
  simp only
  rw [algo_correct p.val p.property _ (size_le_length p)]
  rfl

lemma poly_eval_le (f : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    f.eval n ≤ f.eval 1 * n ^ f.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  simp only [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))

lemma natCode_length (x : ℕ) : (natCode x).length = 2 * bitLength x + 1 := by
  unfold natCode bits; simp; ring

lemma bitLength_mono {x y : ℕ} (h : x ≤ y) : bitLength x ≤ bitLength y := by
  unfold bitLength; exact Nat.add_le_add_right (Nat.log_mono_right h) 1

lemma encodePre_length (p : PreInput) : (encodePre p).length ≤ 6 * bitLength p.val := by
  unfold encodePre
  rw [List.length_append, natCode_length, natCode_length]
  have hs : smallerRoot p.val ≤ p.val := (smallerRoot_spec p.val p.property).1.le
  have := bitLength_mono hs
  have h1 : 1 ≤ bitLength p.val := by unfold bitLength; omega
  omega

theorem balanced_generator_algorithm_BG : balancedAlgorithm := by
  obtain ⟨c, hfin⟩ := HypergraphUnreliability.FPRAS.finite_tm2_of_polyTime Fbal_polytime
  let M : TM2ComputableInTime encodePre id balancedAnswer :=
    { tm := c.tm
      inputAlphabet := c.inputAlphabet
      outputAlphabet := c.outputAlphabet
      time := fun n => c.time.eval n
      outputsFun := fun a => by
        have h := c.outputsFun (encodePre a)
        simp only [encBits_apply] at h
        rw [Fbal_encodePre] at h
        exact h }
  refine ⟨c.time.eval 1 * 6 ^ c.time.natDegree + 1, c.time.natDegree, by omega, M, hfin, ?_⟩
  intro p
  show c.time.eval (encodePre p).length ≤ _
  have hL := encodePre_length p
  have h1 : 1 ≤ bitLength p.val := by unfold bitLength; omega
  have hp1 : 1 ≤ p.val := p.property.1.one_lt.le
  have hL1 : 1 ≤ (encodePre p).length := by
    unfold encodePre; rw [List.length_append, natCode_length]; omega
  calc c.time.eval (encodePre p).length
      ≤ c.time.eval 1 * (encodePre p).length ^ c.time.natDegree := poly_eval_le _ _ hL1
    _ ≤ c.time.eval 1 * (6 * bitLength p.val) ^ c.time.natDegree :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _)
    _ = c.time.eval 1 * 6 ^ c.time.natDegree * 1 * bitLength p.val ^ c.time.natDegree := by
        rw [mul_pow]; ring
    _ ≤ (c.time.eval 1 * 6 ^ c.time.natDegree + 1) * p.val * bitLength p.val ^ c.time.natDegree := by
        gcongr; omega

end RamanujanLiftTower136.Tower.BG

theorem solution : RamanujanLiftTower136.Tower.balancedAlgorithm :=
  RamanujanLiftTower136.Tower.BG.balanced_generator_algorithm_BG
