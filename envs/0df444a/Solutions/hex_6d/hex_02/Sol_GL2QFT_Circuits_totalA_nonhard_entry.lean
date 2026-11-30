-- Prove2me | solution 1 for GL2QFT.Circuits.totalA_nonhard_entry
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T21:02:44.223259+00:00
-- url     : https://prove2.me/submissions/1852fef8-338a-4b92-bb2e-593d5e95b3e8

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Theorems.hex_17.hex_50.Thm_GL2QFT_Circuits_A70_small_blocks

set_option autoImplicit false

noncomputable section

open Classical
open scoped ComplexConjugate Matrix

namespace GL2QFT_TotalANonHardEntry_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

/-! ### Section 1: Character algebra and complete non-hard `A70` entry characterization -/

lemma card_Fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  have hdim : Module.finrank (ZMod D.p) D.Fq = D.r := by
    rw [(AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  rw [Module.card_eq_pow_finrank (K := ZMod D.p) (V := D.Fq), ZMod.card, hdim, FieldData.q]

lemma card_Fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  have hdim : Module.finrank D.Fq D.Fq2 = 2 := by
    rw [(AdjoinRoot.powerBasis' D.F_monic).finrank, AdjoinRoot.powerBasis'_dim, D.F_deg]
  rw [Module.card_eq_pow_finrank (K := D.Fq) (V := D.Fq2), card_Fq, hdim]

lemma h_ne_zero (D : FieldData) : D.h ≠ 0 := by
  intro h0
  have hord := D.h_order
  rw [h0, orderOf_zero] at hord
  have hq : 1 < D.q := D.one_lt_q
  change 0 = D.q ^ 2 - 1 at hord
  have hsq : 1 < D.q ^ 2 := by nlinarith
  omega

lemma gen_algebraMap (D : FieldData) : algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  unfold FieldData.gen
  have hnorm := FiniteField.algebraMap_norm_eq_pow (K := D.Fq) (K' := D.Fq2) (x := D.h)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_Fq2, card_Fq] at hnorm
  have hq : 1 < D.q := D.one_lt_q
  have hsq : 1 ≤ D.q ^ 2 := by nlinarith
  have hdiv : (D.q ^ 2 - 1) / (D.q - 1) = D.q + 1 := by
    have hmul : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by zify [hq.le, hsq]; ring
    rw [hmul, Nat.mul_div_cancel _ (by omega)]
  rwa [hdiv] at hnorm

lemma gen_order (D : FieldData) : orderOf D.gen = D.q - 1 := by
  have hinj := RingHom.injective (algebraMap D.Fq D.Fq2)
  have hord_map : orderOf ((algebraMap D.Fq D.Fq2).toMonoidHom D.gen) = orderOf D.gen :=
    orderOf_injective (algebraMap D.Fq D.Fq2).toMonoidHom hinj D.gen
  let hu : D.Fq2ˣ := Units.mk0 D.h (h_ne_zero D)
  have hu_pow : ((hu ^ (D.q + 1) : D.Fq2ˣ) : D.Fq2) = D.h ^ (D.q + 1) := by simp [hu]
  have hu_ord : orderOf hu = D.q ^ 2 - 1 := by
    rw [← orderOf_units, Units.val_mk0, D.h_order]; rfl
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = orderOf D.gen at hord_map
  rw [← hord_map, gen_algebraMap, ← hu_pow, orderOf_units, orderOf_pow, hu_ord]
  have hq : 1 < D.q := D.one_lt_q
  have hsq : 1 ≤ D.q ^ 2 := by nlinarith
  have hmul : D.q ^ 2 - 1 = (D.q - 1) * (D.q + 1) := by zify [hq.le, hsq]; ring
  rw [hmul, Nat.gcd_eq_right (dvd_mul_left (D.q + 1) (D.q - 1))]
  exact Nat.mul_div_cancel _ (by omega)

lemma exp_two_pi_I_mod {N : ℕ} (hN : 0 < N) {a b : ℕ} (hab : a ≡ b [MOD N]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (N : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let k : ℤ := (a / N : ℤ) - (b / N : ℤ)
  have haN : (N : ℤ) * (a / N : ℤ) + (a % N : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a N
  have hbN : (N : ℤ) * (b / N : ℤ) + (b % N : ℤ) = (b : ℤ) := by
    exact_mod_cast Nat.div_add_mod b N
  have hrZ : (a % N : ℤ) = (b % N : ℤ) := by exact_mod_cast (hab : a % N = b % N)
  have hZ : (a : ℤ) = (b : ℤ) + k * (N : ℤ) := by dsimp [k]; linarith
  have ha : (a : ℂ) = (b : ℂ) + (k : ℂ) * (N : ℂ) := by exact_mod_cast hZ
  have hexp : 2 * Real.pi * Complex.I * (a : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I * (b : ℂ) / (N : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [ha]; field_simp [hN0]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma generator_surj (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : ∃ n : ℕ, D.gen ^ n = x := by
  have hq : 1 < D.q := D.one_lt_q
  have hg0 : D.gen ≠ 0 := by
    intro h0; have h1 := gen_order D; rw [h0, orderOf_zero] at h1; omega
  let u : D.Fqˣ := Units.mk0 D.gen hg0
  have hu_ord : orderOf u = D.q - 1 := by rw [← orderOf_units, Units.val_mk0, gen_order]
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_le_card
    rw [Nat.card_zpowers, hu_ord, Nat.card_eq_fintype_card, Fintype.card_units, card_Fq]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (Units.mk0 x hx))
  let N := D.q - 1
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (by omega)
  let r : ℕ := (k % (N : ℤ)).toNat
  have hr_cast : (r : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hNpos.ne')
  have huN : u ^ (N : ℤ) = 1 := by
    rw [zpow_natCast]; dsimp [N]; rw [← hu_ord, pow_orderOf_eq_one]
  have hk_eq : u ^ k = u ^ r := by
    have hdiv : (N : ℤ) * (k / (N : ℤ)) + k % (N : ℤ) = k := Int.mul_ediv_add_emod k N
    calc u ^ k = u ^ ((N : ℤ) * (k / (N : ℤ)) + k % (N : ℤ)) := by rw [hdiv]
      _ = (u ^ (N : ℤ)) ^ (k / (N : ℤ)) * u ^ (k % (N : ℤ)) := by rw [zpow_add, zpow_mul]
      _ = u ^ (r : ℤ) := by rw [huN, one_zpow, one_mul, hr_cast]
      _ = u ^ r := zpow_natCast u r
  exact ⟨r, by simpa [u] using congrArg (fun v : D.Fqˣ => (v : D.Fq)) (hk_eq.symm.trans hk)⟩

lemma dlog_spec (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.gen ^ D.dlog x = x := by
  have hex := generator_surj D hx
  unfold FieldData.dlog; rw [dif_pos hex]; exact Nat.find_spec hex

lemma chi_eq_of_pow (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) {n : ℕ} (hn : D.gen ^ n = x) :
    D.chi α x = Complex.exp (2 * Real.pi * Complex.I * ((α.val * n : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)) := by
  have hq : 1 < D.q := D.one_lt_q
  have hg0 : D.gen ≠ 0 := by
    intro h0; have h1 := gen_order D; rw [h0, orderOf_zero] at h1; omega
  let u := Units.mk0 D.gen hg0
  have hu : u ^ n = u ^ D.dlog x := by ext; simp [u, hn, dlog_spec D hx]
  have hmod_ord : n ≡ D.dlog x [MOD orderOf u] := pow_eq_pow_iff_modEq.mp hu
  rw [← orderOf_units, Units.val_mk0, gen_order D] at hmod_ord
  simp only [FieldData.chi, if_neg hx]
  exact exp_two_pi_I_mod (by omega) (hmod_ord.symm.mul_left α.val)

lemma chi_add (D : FieldData) (α β : D.Lab) (x : D.Fq) : D.chi (α + β) x = D.chi α x * D.chi β x := by
  have hq : 1 < D.q := D.one_lt_q
  have : NeZero (D.q - 1) := ⟨by omega⟩
  by_cases hx : x = 0
  · simp [FieldData.chi, hx]
  · obtain ⟨n, hn⟩ := generator_surj D hx
    rw [chi_eq_of_pow D (α + β) hx hn, chi_eq_of_pow D α hx hn, chi_eq_of_pow D β hx hn]
    have hm1 : (α + β).val * n ≡ (α.val + β.val) * n [MOD (D.q - 1)] := by
      rw [ZMod.val_add]; exact (Nat.mod_modEq (α.val + β.val) (D.q - 1)).mul_right n
    rw [exp_two_pi_I_mod (by omega) hm1, ← Complex.exp_add]; congr 1; push_cast; ring

lemma chi_mul (D : FieldData) (α : D.Lab) (x y : D.Fq) : D.chi α (x * y) = D.chi α x * D.chi α y := by
  by_cases hx : x = 0
  · simp [FieldData.chi, hx]
  · by_cases hy : y = 0
    · simp [FieldData.chi, hy]
    · obtain ⟨nx, hnx⟩ := generator_surj D hx
      obtain ⟨ny, hny⟩ := generator_surj D hy
      have hxy_pow : D.gen ^ (nx + ny) = x * y := by rw [pow_add, hnx, hny]
      rw [chi_eq_of_pow D α (mul_ne_zero hx hy) hxy_pow,
        chi_eq_of_pow D α hx hnx, chi_eq_of_pow D α hy hny, ← Complex.exp_add]
      congr 1; push_cast; ring

lemma chi_one (D : FieldData) (α : D.Lab) : D.chi α 1 = 1 := by
  rw [chi_eq_of_pow D α one_ne_zero (pow_zero D.gen)]; simp

lemma chi_zero_lab (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.chi 0 x = 1 := by
  simp [FieldData.chi, hx]

lemma chi_conj (D : FieldData) (α : D.Lab) (x : D.Fq) : starRingEnd ℂ (D.chi α x) = D.chi (-α) x := by
  by_cases hx : x = 0
  · simp [FieldData.chi, hx]
  · have hq : 1 < D.q := D.one_lt_q
    have hnorm : ‖D.chi α x‖ = 1 := by
      simp only [FieldData.chi, if_neg hx]
      have har : 2 * Real.pi * Complex.I * ↑(ZMod.val α * D.dlog x) / ((D.q - 1 : ℕ) : ℂ) =
          ↑((2 * Real.pi * (ZMod.val α * D.dlog x : ℕ) / ((D.q - 1 : ℕ) : ℝ)) : ℝ) * Complex.I := by
        push_cast; ring
      rw [har, Complex.norm_exp_ofReal_mul_I]
    have hmul : D.chi (-α) x * D.chi α x = 1 := by
      rw [← chi_add, neg_add_cancel, chi_zero_lab D hx]
    have hmul' : starRingEnd ℂ (D.chi α x) * D.chi α x = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    have hne : D.chi α x ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact mul_right_cancel₀ hne (hmul'.trans hmul.symm)

lemma chi_inv (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) : D.chi α x⁻¹ = D.chi (-α) x := by
  have h1 : D.chi α x⁻¹ * D.chi α x = 1 := by rw [← chi_mul, inv_mul_cancel₀ hx, chi_one]
  have h2 : D.chi (-α) x * D.chi α x = 1 := by rw [← chi_add, neg_add_cancel, chi_zero_lab D hx]
  exact mul_right_cancel₀ (fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1) (h1.trans h2.symm)

lemma chi_neg_one_sq (D : FieldData) (α : D.Lab) : D.chi α (-1) * D.chi α (-1) = 1 := by
  rw [← chi_mul, neg_one_mul, neg_neg, chi_one]

lemma chi_neg_one_symm (D : FieldData) (α : D.Lab) : D.chi (-α) (-1) = D.chi α (-1) := by
  have hsq := chi_neg_one_sq D α
  have hne : D.chi α (-1) ≠ 0 := fun h => by rw [h, zero_mul] at hsq; exact zero_ne_one hsq
  have h2 := chi_add D α (-α) (-1)
  rw [add_neg_cancel, chi_zero_lab D (neg_ne_zero.mpr one_ne_zero), mul_comm] at h2
  exact mul_right_cancel₀ hne (h2.symm.trans hsq.symm)

lemma chi_neg_one_eq (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    D.chi α (-1) = if (D.p != 2) && (α.val.testBit 0) then -1 else 1 := by
  by_cases hp2 : D.p = 2
  · have hp0 : ((D.p : ℕ) : D.Fq) = 0 := by
      rw [← map_natCast (algebraMap (ZMod D.p) D.Fq) D.p, ZMod.natCast_self, map_zero]
    have h2zero : (2 : D.Fq) = 0 := by simpa [hp2] using hp0
    have hm1 : (-1 : D.Fq) = 1 := calc (-1 : D.Fq) = -1 + 2 := by rw [h2zero, add_zero]
      _ = 1 := by ring
    rw [hm1, chi_eq_of_pow D α one_ne_zero (pow_zero D.gen)]
    simp [hp2]
  · have hp_odd : D.p % 2 = 1 := D.hp.eq_two_or_odd.resolve_left hp2
    have hq_odd : D.q % 2 = 1 := by
      change (D.p ^ D.r) % 2 = 1; rw [Nat.pow_mod, hp_odd, one_pow]; decide
    let m := (D.q - 1) / 2
    have hm_lt : m < orderOf D.gen := by rw [gen_order]; omega
    have hx_ne1 : D.gen ^ m ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) hm_lt
    have hx_sq : (D.gen ^ m) ^ 2 = 1 := by
      rw [← pow_mul, show m * 2 = D.q - 1 by omega, ← gen_order, pow_orderOf_eq_one]
    have hx_neg1 : D.gen ^ m = -1 := by
      have hfac : (D.gen ^ m - 1) * (D.gen ^ m + 1) = 0 := by linear_combination hx_sq
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact absurd (sub_eq_zero.mp h0) hx_ne1
      · exact eq_neg_of_add_eq_zero_left h0
    rw [chi_eq_of_pow D α (neg_ne_zero.mpr one_ne_zero) hx_neg1]
    have hq0 : ((D.q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2 : ((2 * m : ℕ) : ℂ) = ((D.q - 1 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : 2 * m = D.q - 1)
    have h_mul : 2 * Real.pi * Complex.I * ((α.val * m : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ) =
        (α.val : ℂ) * (Real.pi * Complex.I) := by
      calc 2 * Real.pi * Complex.I * ((α.val * m : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)
          = (α.val : ℂ) * (Real.pi * Complex.I) * ((2 * m : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ) := by
              push_cast; ring
        _ = (α.val : ℂ) * (Real.pi * Complex.I) := by rw [hm2]; field_simp [hq0]
    rw [h_mul, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    simp only [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one α.val with hpar | hpar
    · rw [if_neg (by simp [hpar])]; exact Even.neg_one_pow (Nat.even_iff.mpr hpar)
    · rw [if_pos (by simp [hp2, hpar])]; exact Odd.neg_one_pow (Nat.odd_iff.mpr hpar)

lemma psi_add (D : FieldData) (x y : D.Fq) : D.psi (x + y) = D.psi x * D.psi y := by
  have : NeZero D.p := ⟨D.hp.ne_zero⟩
  unfold FieldData.psi
  rw [map_add]
  have hm : (Algebra.trace (ZMod D.p) D.Fq x + Algebra.trace (ZMod D.p) D.Fq y).val ≡
      (Algebra.trace (ZMod D.p) D.Fq x).val + (Algebra.trace (ZMod D.p) D.Fq y).val [MOD D.p] := by
    rw [ZMod.val_add]; exact Nat.mod_modEq _ _
  rw [exp_two_pi_I_mod D.hp.pos hm, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma psi_zero (D : FieldData) : D.psi 0 = 1 := by simp [FieldData.psi]

lemma psi_conj (D : FieldData) (x : D.Fq) : starRingEnd ℂ (D.psi x) = D.psi (-x) := by
  have hnorm : ‖D.psi x‖ = 1 := by
    unfold FieldData.psi
    have har : 2 * Real.pi * Complex.I * ↑(Algebra.trace (ZMod D.p) D.Fq x).val / ↑D.p =
        ↑((2 * Real.pi * ((Algebra.trace (ZMod D.p) D.Fq x).val : ℕ) / (D.p : ℝ)) : ℝ) * Complex.I := by
      push_cast; ring
    rw [har, Complex.norm_exp_ofReal_mul_I]
  have hmul : D.psi (-x) * D.psi x = 1 := by rw [← psi_add, neg_add_cancel, psi_zero]
  have hmul' : starRingEnd ℂ (D.psi x) * D.psi x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  exact mul_right_cancel₀ (fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm) (hmul'.trans hmul.symm)

lemma psi_sum_all (D : FieldData) : ∑ x : D.Fq, D.psi x = 0 := by
  let _ : FiniteDimensional (ZMod D.p) D.Fq := (AdjoinRoot.powerBasis' D.f_monic).finite
  obtain ⟨c, hc⟩ := Algebra.trace_surjective (ZMod D.p) D.Fq (1 : ZMod D.p)
  have hpsi_ne1 : D.psi c ≠ 1 := by
    unfold FieldData.psi; rw [hc]
    have : Fact (1 < D.p) := ⟨D.hp.one_lt⟩
    rw [ZMod.val_one D.p, Nat.cast_one, mul_one]
    intro h1; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hp0 : (D.p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.hp.ne_zero
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have h2pi_eq : (2 : ℂ) * Real.pi * Complex.I = k * (D.p : ℂ) * (2 * Real.pi * Complex.I) := by
      have : 2 * Real.pi * Complex.I / (D.p : ℂ) = k * (2 * Real.pi * Complex.I) := hk
      calc (2 : ℂ) * Real.pi * Complex.I = (2 * Real.pi * Complex.I / (D.p : ℂ)) * D.p := by
            field_simp [hp0]
        _ = k * (D.p : ℂ) * (2 * Real.pi * Complex.I) := by rw [this]; ring
    have hk_eq : (1 : ℂ) = k * (D.p : ℂ) := by
      exact mul_right_cancel₀ h2pi (by linear_combination h2pi_eq)
    have hre : (1 : ℤ) = k * (D.p : ℤ) := by have := congrArg Complex.re hk_eq; norm_cast at this
    have hle : (D.p : ℤ) ≤ 1 := Int.le_of_dvd one_pos ⟨k, hre.trans (mul_comm k _)⟩
    have := D.hp.two_le; omega
  have hshift : D.psi c * ∑ x : D.Fq, D.psi x = ∑ x : D.Fq, D.psi x := by
    rw [Finset.mul_sum]
    calc ∑ x : D.Fq, D.psi c * D.psi x = ∑ x : D.Fq, D.psi (c + x) :=
          Finset.sum_congr rfl fun x _ => (psi_add D c x).symm
      _ = ∑ x : D.Fq, D.psi x := Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun _ => rfl)
  exact (mul_eq_zero.mp (by linear_combination hshift : (D.psi c - 1) * _ = 0)).resolve_left
    (sub_ne_zero.mpr hpsi_ne1)

lemma sum_conj_psi_mul (D : FieldData) (x : D.Fq) :
    ∑ t : D.Fq with t ≠ 0, starRingEnd ℂ (D.psi (t * x)) = if x = 0 then (D.q - 1 : ℂ) else -1 := by
  have hsplit := Finset.sum_add_sum_compl (Finset.univ.filter (fun t : D.Fq => t ≠ 0))
    (fun t => starRingEnd ℂ (D.psi (t * x)))
  have hcomp : (Finset.univ.filter (fun t : D.Fq => t ≠ 0))ᶜ = {0} := by ext t; simp
  rw [hcomp, Finset.sum_singleton, zero_mul, psi_zero, map_one] at hsplit
  have h0 : ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0), starRingEnd ℂ (D.psi (t * x)) =
      (∑ t : D.Fq, starRingEnd ℂ (D.psi (t * x))) - 1 := by linear_combination hsplit
  change ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0), starRingEnd ℂ (D.psi (t * x)) = _
  rw [h0]
  by_cases hx : x = 0
  · subst hx; simp [psi_zero, card_Fq]
  · have hbij : ∑ t : D.Fq, starRingEnd ℂ (D.psi (t * x)) = ∑ y : D.Fq, D.psi (-y) := by
      simp_rw [psi_conj]; exact Fintype.sum_equiv (Equiv.mulRight₀ x hx) _ _ (fun _ => rfl)
    have hneg : ∑ y : D.Fq, D.psi (-y) = ∑ y : D.Fq, D.psi y :=
      Fintype.sum_equiv (Equiv.neg D.Fq) _ _ (fun _ => rfl)
    rw [hbij, hneg, psi_sum_all, zero_sub, if_neg hx]

lemma chi_sum_ne_zero (D : FieldData) (α : D.Lab) (hα : α ≠ 0) :
    ∑ t : D.Fq with t ≠ 0, D.chi α t = 0 := by
  have hq : 1 < D.q := D.one_lt_q
  have : NeZero (D.q - 1) := ⟨by omega⟩
  have hg0 : D.gen ≠ 0 := by intro h0; have h1 := gen_order D; rw [h0, orderOf_zero] at h1; omega
  have hchi_ne1 : D.chi α D.gen ≠ 1 := by
    rw [chi_eq_of_pow D α hg0 (pow_one D.gen), mul_one]; intro h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hq0 : ((D.q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have h2pi_eq : 2 * Real.pi * Complex.I * (α.val : ℂ) = k * ((D.q - 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have : 2 * Real.pi * Complex.I * (α.val : ℂ) / ((D.q - 1 : ℕ) : ℂ) = k * (2 * Real.pi * Complex.I) := hk
      calc 2 * Real.pi * Complex.I * (α.val : ℂ)
          = (2 * Real.pi * Complex.I * (α.val : ℂ) / ((D.q - 1 : ℕ) : ℂ)) * ((D.q - 1 : ℕ) : ℂ) := by
            field_simp [hq0]
        _ = k * ((D.q - 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by rw [this]; ring
    have hk_eq : (α.val : ℂ) = k * ((D.q - 1 : ℕ) : ℂ) := by
      exact mul_left_cancel₀ h2pi (by linear_combination h2pi_eq)
    have hZ : (α.val : ℤ) = k * (D.q - 1 : ℕ) := by
      have := congrArg Complex.re hk_eq; norm_cast at this
    have hnat : D.q - 1 ∣ α.val := Int.natCast_dvd_natCast.mp ⟨k, by linarith⟩
    exact hα ((ZMod.val_eq_zero α).mp (Nat.eq_zero_of_dvd_of_lt hnat (ZMod.val_lt α)))
  have hshift : D.chi α D.gen * ∑ t : D.Fq with t ≠ 0, D.chi α t =
      ∑ t : D.Fq with t ≠ 0, D.chi α t := by
    rw [Finset.mul_sum]; simp_rw [← chi_mul]
    refine Finset.sum_nbij (fun t => D.gen * t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact mul_ne_zero hg0 ht
    · intro t1 _ t2 _ h; exact mul_left_cancel₀ hg0 h
    · intro y hy; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨D.gen⁻¹ * y, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact mul_ne_zero (inv_ne_zero hg0) hy
      · dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hg0, one_mul]
    · intro _ _; rfl
  exact (mul_eq_zero.mp (by linear_combination hshift : (D.chi α D.gen - 1) * _ = 0)).resolve_left
    (sub_ne_zero.mpr hchi_ne1)

lemma gauss_conj (D : FieldData) (δ : D.Lab) :
    starRingEnd ℂ (D.gauss δ) = D.chi δ (-1) * D.gauss (-δ) := by
  unfold FieldData.gauss FieldData.gaussG
  simp only [one_mul, map_sum, map_mul, chi_conj, psi_conj]
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun x => -x) (fun x hx => by simpa using hx)
    (fun _ _ _ _ h => neg_inj.mp h) (fun y hy => ⟨-y, by simpa using hy, neg_neg y⟩) (fun x _ => ?_)
  rw [← chi_neg_one_symm D δ, ← mul_assoc, ← chi_mul, neg_one_mul, neg_neg]

lemma psModel_wGL_apply (D : FieldData) (α β : D.Lab) (y x : Option D.Fq) :
    D.psModel α β (wGL D : Matrix (Fin 2) (Fin 2) D.Fq) y x =
      match x with
      | none => if y = some 0 then 1 else 0
      | some z => if z = 0 then (if y = none then 1 else 0)
                  else if y = some z⁻¹ then D.chi α z * D.chi β (-z⁻¹) else 0 := by
  simp only [FieldData.psModel, wGL, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add, div_one, one_div, chi_one, mul_one]
  cases x with
  | none => simp [chi_one]
  | some z =>
    by_cases hz : z = 0
    · simp [hz]
    · dsimp only; rw [if_pos hz, if_neg hz, div_eq_mul_inv, zero_sub, neg_one_mul]

lemma psModel_wGL_isHermitian (D : FieldData) (α β : D.Lab) :
    (D.psModel α β (wGL D : Matrix (Fin 2) (Fin 2) D.Fq)).conjTranspose =
      D.psModel α β (wGL D : Matrix (Fin 2) (Fin 2) D.Fq) := by
  ext y x
  rw [Matrix.conjTranspose_apply, RCLike.star_def, psModel_wGL_apply, psModel_wGL_apply]
  cases x with
  | none =>
    cases y with
    | none => simp
    | some y => by_cases hy : y = 0 <;> simp [hy]
  | some x =>
    cases y with
    | none => by_cases hx : x = 0 <;> simp [hx]
    | some y =>
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · simp [hx, hy]
      · simp [hx, hy, eq_comm]
      · simp [hx, hy, eq_comm]
      · simp only [if_neg hx, if_neg hy, Option.some.injEq]
        by_cases hxy : x = y⁻¹
        · have hyx : y = x⁻¹ := by rw [hxy, inv_inv]
          simp only [if_pos hxy, if_pos hyx, map_mul, chi_conj]
          rw [hxy, inv_inv, chi_inv D α hy, ← inv_neg, chi_inv D (-β) (neg_ne_zero.mpr hy), neg_neg]
        · have hyx : y ≠ x⁻¹ := fun h => hxy (by rw [h, inv_inv])
          simp [hxy, hyx]

lemma matEntry_conj_of_hermitian {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ)
    (hM : M.conjTranspose = M) (u v : ι → ℂ) :
    starRingEnd ℂ (matEntry M u v) = matEntry M v u := by
  unfold matEntry
  simp only [map_sum, map_mul]
  have h2 : ∀ x, starRingEnd ℂ (starRingEnd ℂ (u x)) = u x := fun x => star_star (u x)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  have hxy : starRingEnd ℂ (M x y) = M y x := by
    have := congrArg (fun A : Matrix ι ι ℂ => A y x) hM
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using this
  rw [h2 x, hxy]; ring

lemma matEntry_eq_sum_conj_mulVec {X : Type} [Fintype X] (M : Matrix X X ℂ) (u v : X → ℂ) :
    matEntry M u v = ∑ x, starRingEnd ℂ (u x) * (M *ᵥ v) x := by
  simp only [matEntry, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma psVec_some_none_norm (D : FieldData) (β : D.Lab) :
    ∑ y : Option D.Fq, starRingEnd ℂ (D.psVec β (some none) y) * D.psVec β (some none) y = 1 := by
  rw [Fintype.sum_option]
  simp only [FieldData.psVec, mul_zero, zero_add]
  have hqpos : (0 : ℝ) ≤ D.q := Nat.cast_nonneg _
  have hqne : (D.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.one_lt_q; omega)
  have hsq : starRingEnd ℂ (FieldData.isqrt D.q) * FieldData.isqrt D.q = (D.q : ℂ)⁻¹ := by
    simp only [FieldData.isqrt, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hqpos, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [Finset.sum_const, Finset.card_univ, card_Fq, nsmul_eq_mul, hsq]
  exact mul_inv_cancel₀ hqne

lemma labMu_inl_eq_cases (D : FieldData) (α β : D.Lab) (μ : D.Irr)
    (h : labMu D μ (.inl (α, β)) () ≠ none) :
    (α = β ∧ (μ = .inl α ∨ μ = .inr (.inl α))) ∨
    (∃ hlt : α.val < β.val, μ = .inr (.inr (.inl ⟨(α, β), hlt⟩))) ∨
    (∃ hba : β.val < α.val, μ = .inr (.inr (.inl ⟨(β, α), hba⟩))) := by
  rcases μ with δ | δ | ⟨⟨a, b⟩, hab⟩ | k
  · simp only [labMu] at h
    split_ifs at h with heq
    · rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
      have hαβ : α = β := h1.trans h2.symm
      have hδα : δ = α := h1.symm; subst hδα
      exact Or.inl ⟨hαβ, Or.inl rfl⟩
    · exact absurd rfl h
  · simp only [labMu] at h
    split_ifs at h with heq
    · rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
      have hαβ : α = β := h1.trans h2.symm
      have hδα : δ = α := h1.symm; subst hδα
      exact Or.inl ⟨hαβ, Or.inr rfl⟩
    · exact absurd rfl h
  · simp only [labMu] at h
    split_ifs at h with h1 h2
    · obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h1; subst ha; subst hb
      exact Or.inr (Or.inl ⟨hab, rfl⟩)
    · obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h2; subst ha; subst hb
      exact Or.inr (Or.inr ⟨hab, rfl⟩)
    · exact absurd rfl h
  · simp [labMu] at h

lemma sum_BBas_inl {D : FieldData} {α β : D.Lab} (f : D.BBas (.inl (α, β)) → ℂ) :
    ∑ P : D.BBas (.inl (α, β)), f P = f () := by
  let _ : Unique (D.BBas (.inl (α, β))) := ⟨⟨()⟩, fun _ => rfl⟩
  exact Fintype.sum_unique f

lemma sum_BBas_inl_const {D : FieldData} {α β : D.Lab} (f : D.BBas (.inl (α, β)) → ℂ) (c : ℂ)
    (hf : ∀ P : D.BBas (.inl (α, β)), f P = c) :
    ∑ P : D.BBas (.inl (α, β)), f P = c := by
  let _ : Unique (D.BBas (.inl (α, β))) := ⟨⟨()⟩, fun _ => rfl⟩
  rw [Fintype.sum_unique, hf]

lemma sum_BBas_inr_single {D : FieldData} {γ : D.Lab} (δ : D.BBas (.inr γ))
    (f : D.BBas (.inr γ) → ℂ) (h0 : ∀ P, P ≠ δ → f P = 0) :
    ∑ P : D.BBas (.inr γ), f P = f δ :=
  Fintype.sum_eq_single δ h0

lemma tLab_inr_eq {D : FieldData} {γ a b : D.Lab} (h : a + b = γ) :
    tLab D (.inr γ) (a, b) = some (a : D.BBas (.inr γ)) := by
  unfold tLab; dsimp only; rw [if_pos h]; rfl

lemma A70_vanish_of_labMu_l_none (D : FieldData) (l lt κ : D.BIrr) (ω : Bool) (μ : D.Irr)
    (hl : ∀ P : D.BBas l, labMu D μ l P = none) : A70 D l lt κ ω μ = 0 := by
  rw [A70.eq_def]
  cases ω
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hcond
    · rw [Finset.sum_eq_zero]
      · simp
      · intro P _; rw [Finset.sum_eq_zero]
        intro Pt _; simp [Rent, hl P]
    · rfl
  · simp only [↓reduceIte]
    cases κ with
    | inl ab =>
      dsimp only
      rw [Finset.sum_eq_zero]
      · simp
      · intro P _
        have hzero : (match tLab D lt ab with
            | some Pt => Rent D μ (wGL D) (labMu D μ lt Pt) (labMu D μ l P)
            | none => 0) = 0 := by
          cases tLab D lt ab with
          | none => rfl
          | some Pt => simp [Rent, hl P]
        exact mul_eq_zero_of_left hzero _
    | inr _ => rfl

lemma A70_vanish_of_labMu_lt_none (D : FieldData) (l lt κ : D.BIrr) (ω : Bool) (μ : D.Irr)
    (hlt : ∀ Pt : D.BBas lt, labMu D μ lt Pt = none) : A70 D l lt κ ω μ = 0 := by
  rw [A70.eq_def]
  cases ω
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hcond
    · rw [Finset.sum_eq_zero]
      · simp
      · intro P _; rw [Finset.sum_eq_zero]
        intro Pt _; simp [Rent, hlt]
    · rfl
  · simp only [↓reduceIte]
    cases κ with
    | inl ab =>
      dsimp only
      rw [Finset.sum_eq_zero]
      · simp
      · intro P _
        have hzero : (match tLab D lt ab with
            | some Pt => Rent D μ (wGL D) (labMu D μ lt Pt) (labMu D μ l P)
            | none => 0) = 0 := by
          cases tLab D lt ab with
          | none => rfl
          | some Pt => simp [Rent, hlt Pt]
        exact mul_eq_zero_of_left hzero _
    | inr _ => rfl

lemma A70_case1c (D : FieldData) (α β : D.Lab) (hlt : β.val < α.val) :
    A70 D (.inl (α, β)) (.inl (α, β)) (.inl (α, β)) false (.inr (.inr (.inl ⟨(β, α), hlt⟩))) = 1 := by
  rw [A70.eq_def, if_neg Bool.false_ne_true, dif_pos ⟨rfl, rfl⟩]
  have hB1 : Fintype.card (D.BBas (.inl (α, β))) = 1 := Fintype.card_unit
  have hbas : Fintype.card (D.Bas (.inr (.inr (.inl ⟨(β, α), hlt⟩)))) = D.q + 1 := by
    change Fintype.card (Option (Option D.Lab)) = D.q + 1
    rw [Fintype.card_option, Fintype.card_option, ZMod.card]
    have := D.one_lt_q; omega
  have hpre : ((Real.sqrt ((Fintype.card (D.Bas (.inr (.inr (.inl ⟨(β, α), hlt⟩)))) : ℝ) * 1 /
      ((Fintype.card (D.BBas (.inl (α, β))) : ℝ) * (Fintype.card (D.BBas (.inl (α, β))) : ℝ) *
        (Fintype.card (D.BBas (.inl (α, β))) : ℝ) * (D.q + 1))) : ℂ)) = 1 := by
    rw [hbas, hB1]; push_cast
    have hqpos : (0 : ℝ) < D.q + 1 := by positivity
    rw [mul_one, one_mul, one_mul, one_mul, div_self hqpos.ne', Real.sqrt_one, Complex.ofReal_one]
  rw [hpre, one_mul]
  refine sum_BBas_inl_const _ 1 fun P => sum_BBas_inl_const _ 1 fun Pt => ?_
  have hne : (α, β) ≠ (β, α) := fun h => absurd (congrArg ZMod.val (congrArg Prod.fst h)) hlt.ne'
  let _ : Subsingleton (D.BBas (.inl (α, β))) := ⟨fun _ _ => rfl⟩
  rw [if_pos (Subsingleton.elim _ _)]
  simp only [map_one, mul_one, Rent, labMu, if_neg hne, if_pos rfl]
  change D.R (.inr (.inr (.inl ⟨(β, α), hlt⟩))) 1 (some none) (some none) = 1
  simp only [FieldData.R]
  rw [matEntry_eq_sum_conj_mulVec]
  have hm1 : D.psModel β α ((1 : D.G) : Matrix (Fin 2) (Fin 2) D.Fq) = 1 := by
    ext y x
    have h1eq : ((1 : D.G) : Matrix (Fin 2) (Fin 2) D.Fq) = 1 := rfl
    rw [h1eq]
    simp only [FieldData.psModel, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      ↓reduceIte, chi_one, mul_one]
    cases x <;> cases y <;> simp [Matrix.one_apply, chi_one]
  rw [hm1, Matrix.one_mulVec]
  exact psVec_some_none_norm D α

lemma A70_case2c (D : FieldData) (α β : D.Lab) (hlt : β.val < α.val) :
    A70 D (.inl (α, β)) (.inl (β, α)) (.inl (β, α)) true (.inr (.inr (.inl ⟨(β, α), hlt⟩))) = 1 := by
  rw [A70.eq_def, if_pos rfl]; dsimp only
  have hB1 : Fintype.card (D.BBas (.inl (α, β))) = 1 := Fintype.card_unit
  have hB2 : Fintype.card (D.BBas (.inl (β, α))) = 1 := Fintype.card_unit
  have hbas : Fintype.card (D.Bas (.inr (.inr (.inl ⟨(β, α), hlt⟩)))) = D.q + 1 := by
    change Fintype.card (Option (Option D.Lab)) = D.q + 1
    rw [Fintype.card_option, Fintype.card_option, ZMod.card]
    have := D.one_lt_q; omega
  have hpre : ((Real.sqrt ((Fintype.card (D.Bas (.inr (.inr (.inl ⟨(β, α), hlt⟩)))) : ℝ) * D.q /
      (1 * (Fintype.card (D.BBas (.inl (α, β))) : ℝ) * (Fintype.card (D.BBas (.inl (β, α))) : ℝ) *
        (D.q + 1))) : ℂ)) = Real.sqrt D.q := by
    rw [hbas, hB1, hB2]; push_cast
    have hqpos : (0 : ℝ) < D.q + 1 := by positivity
    congr 2; field_simp [hqpos.ne']
  rw [hpre, sum_BBas_inl]
  have hne : (α, β) ≠ (β, α) := fun h => absurd (congrArg ZMod.val (congrArg Prod.fst h)) hlt.ne'
  simp only [tLab, ↓reduceIte, utwW, map_one, mul_one, Rent, labMu, if_neg hne]
  change (Real.sqrt D.q : ℂ) * matEntry (D.psModel β α (wGL D : Matrix (Fin 2) (Fin 2) D.Fq))
    (D.psVec α none) (D.psVec α (some none)) = 1
  rw [matEntry_eq_sum_conj_mulVec, Fintype.sum_option]
  have h0 : ∑ y : D.Fq, starRingEnd ℂ (D.psVec α none (some y)) *
      ((D.psModel β α (wGL D : Matrix (Fin 2) (Fin 2) D.Fq)).mulVec (D.psVec α (some none))) (some y) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_; simp [FieldData.psVec]
  rw [h0, add_zero]
  simp only [FieldData.psVec, ↓reduceIte, map_one, one_mul, Matrix.mulVec, dotProduct, psModel_wGL_apply]
  rw [Fintype.sum_option, Finset.sum_eq_single (0 : D.Fq)]
  · simp only [↓reduceIte, reduceCtorEq, mul_zero, zero_add, one_mul]
    simp only [FieldData.isqrt, Complex.ofReal_inv]
    have hqpos : (0 : ℝ) < D.q := Nat.cast_pos.mpr (by have := D.one_lt_q; omega)
    have hsqrt_ne : (Real.sqrt D.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hqpos)
    exact mul_inv_cancel₀ hsqrt_ne
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma wVec_self_eval (D : FieldData) (α : D.Lab) :
    ∀ x : Option D.Fq, D.wVec α α x = match x with
      | none => 0
      | some z => FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q * (if z = 0 then (D.q - 1 : ℂ) else -1) := by
  intro x; unfold FieldData.wVec
  cases x with
  | none => simp [FieldData.vT]
  | some z =>
    simp only [FieldData.vT]
    have hchi : ∀ t : D.Fq, t ≠ 0 → D.chi α t * D.chi (-α) t = 1 := fun t ht => by
      rw [← chi_add, add_neg_cancel, chi_zero_lab D ht]
    have hsum : ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0),
        D.chi α t * D.chi (-α) t * (FieldData.isqrt D.q * starRingEnd ℂ (D.psi (t * z))) =
        FieldData.isqrt D.q * ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0),
          starRingEnd ℂ (D.psi (t * z)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hchi t (Finset.mem_filter.mp ht).2, one_mul]
    rw [hsum, sum_conj_psi_mul D z]
    have hq1 : ((D.q : ℝ) - 1) = ((D.q - 1 : ℕ) : ℝ) := by
      have := D.one_lt_q; push_cast [this.le]; rfl
    rw [hq1]; ring

lemma sqrt_mul_isqrt (m : ℕ) (hm : 0 < m) : (Real.sqrt m : ℂ) * FieldData.isqrt m = 1 := by
  simp only [FieldData.isqrt, Complex.ofReal_inv]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hm)))

lemma nat_mul_isqrt_sq (m : ℕ) (hm : 0 < m) :
    (m : ℂ) * (FieldData.isqrt m * FieldData.isqrt m) = 1 := by
  simp only [FieldData.isqrt, Complex.ofReal_inv]
  have hsq : (Real.sqrt m : ℂ) * Real.sqrt m = (m : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg m)
  rw [← mul_inv, hsq]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')

lemma case3a_matEntry (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    (Real.sqrt ((D.q : ℝ) * D.q / (1 * 1 * (D.q - 1 : ℕ) * (D.q + 1))) : ℂ) *
      matEntry (D.psModel α α (wGL D : Matrix (Fin 2) (Fin 2) D.Fq)) (D.stVec α none) (D.wVec α α) =
    D.chi α (-1) := by
  have hmw : ∀ y : Option D.Fq,
      (∑ x : Option D.Fq, D.psModel α α (wGL D : Matrix (Fin 2) (Fin 2) D.Fq) y x * D.wVec α α x) =
      match y with
      | none => FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q * (D.q - 1 : ℂ)
      | some z => if z = 0 then 0 else -D.chi α (-1) * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q := by
    intro y
    rw [Fintype.sum_option, wVec_self_eval D α none, mul_zero, zero_add]
    simp only [psModel_wGL_apply]
    cases y with
    | none =>
      rw [Finset.sum_eq_single (0 : D.Fq)]
      · simp [wVec_self_eval]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    | some z =>
      dsimp only
      by_cases hz : z = 0
      · subst hz; simp only
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx, Ne.symm hx]
      · rw [if_neg hz, Finset.sum_eq_single z⁻¹]
        · have hz1 : z⁻¹ ≠ 0 := inv_ne_zero hz
          simp only [if_neg hz1, inv_inv, ↓reduceIte]
          simp only [wVec_self_eval D α (some z⁻¹), if_neg hz1]
          have hchi : D.chi α z⁻¹ * D.chi α (-z) = D.chi α (-1) := by
            rw [← chi_mul, mul_neg, inv_mul_cancel₀ hz]
          calc D.chi α z⁻¹ * D.chi α (-z) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q * -1)
              = (D.chi α z⁻¹ * D.chi α (-z)) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q * -1) := rfl
            _ = -D.chi α (-1) * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q := by
                  rw [hchi]; ring
        · intro x _ hx
          by_cases hx0 : x = 0
          · simp [hx0]
          · have hne : z ≠ x⁻¹ := fun h => hx (by rw [h, inv_inv])
            simp [hx0, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [matEntry_eq_sum_conj_mulVec]
  simp only [Matrix.mulVec, dotProduct, hmw]
  rw [Fintype.sum_option]
  have hsum_z : ∑ x : D.Fq, starRingEnd ℂ (D.stVec α none (some x)) *
      (if x = 0 then 0 else -D.chi α (-1) * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q) =
      (D.q - 1 : ℂ) * (FieldData.isqrt (D.q + 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ) *
        (FieldData.isqrt D.q * FieldData.isqrt D.q) * D.chi α (-1)) := by
    have hsplit := Finset.sum_add_sum_compl {0} (fun x : D.Fq =>
      starRingEnd ℂ (D.stVec α none (some x)) *
        (if x = 0 then 0 else -D.chi α (-1) * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q))
    have h0 : ({0} : Finset D.Fq).sum (fun x =>
        starRingEnd ℂ (D.stVec α none (some x)) *
          (if x = 0 then 0 else -D.chi α (-1) * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q)) = 0 := by
      simp
    have hc : ({0} : Finset D.Fq)ᶜ.card = D.q - 1 := by
      rw [Finset.card_compl, card_Fq, Finset.card_singleton]
    have hrest : ∀ x ∈ ({0} : Finset D.Fq)ᶜ,
        starRingEnd ℂ (D.stVec α none (some x)) *
          (if x = 0 then 0 else -D.chi α (-1) * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q) =
        FieldData.isqrt (D.q + 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ) *
          (FieldData.isqrt D.q * FieldData.isqrt D.q) * D.chi α (-1) := by
      intro x hx
      have hx0 : x ≠ 0 := by simpa using hx
      simp only [FieldData.stVec, if_neg hx0, map_mul, map_neg, FieldData.isqrt, Complex.conj_ofReal]
      push_cast; ring
    have hs := Finset.sum_congr rfl hrest
    rw [Finset.sum_const, hc, nsmul_eq_mul] at hs
    have hsum_all := hsplit.symm.trans (by rw [h0, zero_add, hs])
    simpa [show ((D.q + 1 : ℕ) : ℂ) = (D.q : ℂ) + 1 by push_cast; rfl,
      show ((D.q - 1 : ℕ) : ℂ) = (D.q : ℂ) - 1 by push_cast [show 1 ≤ D.q by omega]; rfl] using hsum_all
  rw [hsum_z]
  have hnone : starRingEnd ℂ (D.stVec α none none) *
      (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q * (D.q - 1 : ℂ)) =
      (D.q - 1 : ℂ) * (FieldData.isqrt (D.q + 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ) *
        ((Real.sqrt D.q : ℂ) * FieldData.isqrt D.q) * D.chi α (-1)) := by
    simp only [FieldData.stVec, FieldData.isqrt, map_mul, Complex.conj_ofReal, chi_conj, chi_neg_one_symm]
    push_cast; ring
  rw [hnone]
  have hq_pos : (0 : ℝ) < D.q := by positivity
  have hqm1_pos : (0 : ℝ) < (D.q - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hpre_r : Real.sqrt ((D.q : ℝ) * D.q / (1 * 1 * (D.q - 1 : ℕ) * (D.q + 1))) =
      D.q * (Real.sqrt (D.q - 1 : ℕ))⁻¹ * (Real.sqrt ((D.q + 1 : ℕ) : ℝ))⁻¹ := by
    push_cast
    rw [one_mul, one_mul, Real.sqrt_div (by positivity), Real.sqrt_mul_self hq_pos.le,
      Real.sqrt_mul hqm1_pos.le, div_eq_mul_inv, mul_inv]; ring
  rw [hpre_r]
  have hsq_q1 : (Real.sqrt D.q : ℂ) * FieldData.isqrt D.q = 1 := sqrt_mul_isqrt D.q (by omega)
  have hsq_q2 : (D.q : ℂ) * (FieldData.isqrt D.q * FieldData.isqrt D.q) = 1 := nat_mul_isqrt_sq D.q (by omega)
  have hsq_m : ((D.q - 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ)) = 1 :=
    nat_mul_isqrt_sq (D.q - 1) (by omega)
  have hsq_p : ((D.q + 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q + 1 : ℕ) * FieldData.isqrt (D.q + 1 : ℕ)) = 1 :=
    nat_mul_isqrt_sq (D.q + 1) (by omega)
  have hqm1_c : (D.q : ℂ) - 1 = ((D.q - 1 : ℕ) : ℂ) := by push_cast [show 1 ≤ D.q by omega]; rfl
  have hqp1_c : (D.q : ℂ) + 1 = ((D.q + 1 : ℕ) : ℂ) := by push_cast; rfl
  calc ((D.q * (Real.sqrt (D.q - 1 : ℕ))⁻¹ * (Real.sqrt ((D.q + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          ((D.q - 1 : ℂ) * (FieldData.isqrt (D.q + 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ) *
            ((Real.sqrt D.q : ℂ) * FieldData.isqrt D.q) * D.chi α (-1)) +
           (D.q - 1 : ℂ) * (FieldData.isqrt (D.q + 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ) *
            (FieldData.isqrt D.q * FieldData.isqrt D.q) * D.chi α (-1)))
      = (((D.q - 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ))) *
          ((FieldData.isqrt (D.q + 1 : ℕ) * FieldData.isqrt (D.q + 1 : ℕ)) *
            ((D.q : ℂ) * ((Real.sqrt D.q : ℂ) * FieldData.isqrt D.q) +
             (D.q : ℂ) * (FieldData.isqrt D.q * FieldData.isqrt D.q))) * D.chi α (-1) := by
          simp only [FieldData.isqrt, hqm1_c]; push_cast; ring
    _ = 1 * ((FieldData.isqrt (D.q + 1 : ℕ) * FieldData.isqrt (D.q + 1 : ℕ)) * ((D.q : ℂ) * 1 + 1)) *
          D.chi α (-1) := by rw [hsq_m, hsq_q1, hsq_q2]
    _ = ((D.q + 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q + 1 : ℕ) * FieldData.isqrt (D.q + 1 : ℕ)) *
          D.chi α (-1) := by rw [one_mul, ← hqp1_c]; ring
    _ = D.chi α (-1) := by rw [hsq_p, one_mul]

lemma A70_case3a (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    A70 D (.inl (α, α)) (.inr (2 * α)) (.inl (α, α)) true (.inr (.inl α)) = D.chi α (-1) := by
  rw [A70.eq_def, if_pos rfl]; dsimp only
  have hB1 : Fintype.card (D.BBas (.inl (α, α))) = 1 := Fintype.card_unit
  have hB2 : Fintype.card (D.BBas (.inr (2 * α))) = D.q - 1 := ZMod.card _
  have hbas : Fintype.card (D.Bas (.inr (.inl α))) = D.q := by
    change Fintype.card (Option D.Lab) = D.q
    rw [Fintype.card_option, ZMod.card]; omega
  rw [hbas, hB1, hB2, sum_BBas_inl, tLab_inr_eq (show α + α = 2 * α by ring)]
  simp only [utwW, ↓reduceIte, map_one, mul_one, one_mul, Rent, labMu, two_mul, FieldData.R, Nat.cast_one]
  rw [show D.stVec α (some α) = D.wVec α α from rfl, ← matEntry_conj_of_hermitian _ (psModel_wGL_isHermitian D α α)]
  have h3 := congrArg (starRingEnd ℂ) (case3a_matEntry D hq α)
  simp only [one_mul, map_mul, Complex.conj_ofReal, chi_conj, chi_neg_one_symm] at h3
  exact h3

lemma case3b_matEntry (D : FieldData) (hq : 2 < D.q) (α β : D.Lab) :
    (Real.sqrt (((D.q + 1 : ℕ) : ℝ) * D.q / (1 * 1 * (D.q - 1 : ℕ) * (D.q + 1))) : ℂ) *
      matEntry (D.psModel α β (wGL D : Matrix (Fin 2) (Fin 2) D.Fq)) (D.psVec β none) (D.wVec β β) = 1 := by
  have hdot : matEntry (D.psModel α β (wGL D : Matrix (Fin 2) (Fin 2) D.Fq)) (D.psVec β none) (D.wVec β β) =
      FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q * (D.q - 1 : ℂ) := by
    rw [matEntry_eq_sum_conj_mulVec, Fintype.sum_option]
    have hsum0 : ∑ y : D.Fq, starRingEnd ℂ (D.psVec β none (some y)) *
        ((D.psModel α β (wGL D : Matrix (Fin 2) (Fin 2) D.Fq)).mulVec (D.wVec β β)) (some y) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_; simp [FieldData.psVec]
    rw [hsum0, add_zero]
    simp only [FieldData.psVec, ↓reduceIte, map_one, one_mul, Matrix.mulVec, dotProduct, psModel_wGL_apply]
    rw [Fintype.sum_option, wVec_self_eval D β none, mul_zero, zero_add, Finset.sum_eq_single (0 : D.Fq)]
    · simp [wVec_self_eval]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdot]
  have hq_pos : (0 : ℝ) < D.q := by positivity
  have hqp1_pos : (0 : ℝ) < D.q + 1 := by positivity
  have hpre_r : Real.sqrt (((D.q + 1 : ℕ) : ℝ) * D.q / (1 * 1 * (D.q - 1 : ℕ) * (D.q + 1))) =
      Real.sqrt D.q * (Real.sqrt (D.q - 1 : ℕ))⁻¹ := by
    push_cast
    rw [one_mul, one_mul, mul_comm (D.q + 1 : ℝ) D.q, mul_div_mul_right _ _ hqp1_pos.ne',
      Real.sqrt_div hq_pos.le, div_eq_mul_inv]
  rw [hpre_r]
  have hsq_q1 : (Real.sqrt D.q : ℂ) * FieldData.isqrt D.q = 1 := sqrt_mul_isqrt D.q (by omega)
  have hsq_m : ((D.q - 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ)) = 1 :=
    nat_mul_isqrt_sq (D.q - 1) (by omega)
  have hqm1_c : (D.q : ℂ) - 1 = ((D.q - 1 : ℕ) : ℂ) := by push_cast [show 1 ≤ D.q by omega]; rfl
  calc ((Real.sqrt D.q * (Real.sqrt (D.q - 1 : ℕ))⁻¹ : ℝ) : ℂ) *
          (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q * (D.q - 1 : ℂ))
      = ((Real.sqrt D.q : ℂ) * FieldData.isqrt D.q) *
          (((D.q - 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ))) := by
          simp only [FieldData.isqrt, hqm1_c]; push_cast; ring
    _ = 1 := by rw [hsq_q1, hsq_m, mul_one]

lemma A70_case3b (D : FieldData) (hq : 2 < D.q) (α β : D.Lab) (hlt : α.val < β.val) :
    A70 D (.inl (α, β)) (.inr (α + β)) (.inl (β, α)) true (.inr (.inr (.inl ⟨(α, β), hlt⟩))) = 1 := by
  rw [A70.eq_def, if_pos rfl]; dsimp only
  have hB1 : Fintype.card (D.BBas (.inl (α, β))) = 1 := Fintype.card_unit
  have hB2 : Fintype.card (D.BBas (.inr (α + β))) = D.q - 1 := ZMod.card _
  have hbas : Fintype.card (D.Bas (.inr (.inr (.inl ⟨(α, β), hlt⟩)))) = D.q + 1 := by
    change Fintype.card (Option (Option D.Lab)) = D.q + 1
    rw [Fintype.card_option, Fintype.card_option, ZMod.card]; omega
  rw [hbas, hB1, hB2, sum_BBas_inl, tLab_inr_eq (add_comm β α)]
  simp only [utwW, ↓reduceIte, map_one, mul_one, one_mul, Rent, labMu, FieldData.R, Nat.cast_one]
  rw [show D.psVec β (some (some β)) = D.wVec β β from rfl, ← matEntry_conj_of_hermitian _ (psModel_wGL_isHermitian D α β)]
  have h3 := congrArg (starRingEnd ℂ) (case3b_matEntry D hq α β)
  simp only [one_mul, map_mul, Complex.conj_ofReal, map_one] at h3
  exact h3

lemma wVec_ne_eval_zero (D : FieldData) (α β : D.Lab) (hne : α ≠ β) : D.wVec α β (some 0) = 0 := by
  unfold FieldData.wVec FieldData.vT
  simp only [mul_zero, psi_zero, map_one, mul_one]
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsum : ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0),
      D.chi β t * D.chi (-α) t * FieldData.isqrt D.q =
      FieldData.isqrt D.q * ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0), D.chi (β - α) t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sub_eq_add_neg, chi_add]; ring
  rw [hsum, chi_sum_ne_zero D (β - α) hsub, mul_zero, mul_zero]

lemma case3c_matEntry (D : FieldData) (hq : 2 < D.q) (α β : D.Lab) (hne : β ≠ α) :
    (Real.sqrt (((D.q + 1 : ℕ) : ℝ) * D.q / (1 * 1 * (D.q - 1 : ℕ) * (D.q + 1))) : ℂ) *
      matEntry (D.psModel β α (wGL D : Matrix (Fin 2) (Fin 2) D.Fq)) (D.psVec α (some none)) (D.wVec α β) =
    zeta D α β := by
  have hmw : ∀ y : Option D.Fq,
      (∑ x : Option D.Fq, D.psModel β α (wGL D : Matrix (Fin 2) (Fin 2) D.Fq) y x * D.wVec α β x) =
      match y with
      | none => 0
      | some z => if z = 0 then 0 else D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹) := by
    intro y
    rw [Fintype.sum_option]
    have hwn : D.wVec α β none = 0 := by simp [FieldData.wVec, FieldData.vT]
    rw [hwn, mul_zero, zero_add]
    simp only [psModel_wGL_apply]
    cases y with
    | none =>
      rw [Finset.sum_eq_single (0 : D.Fq)]
      · simp [wVec_ne_eval_zero D α β hne.symm]
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    | some z =>
      dsimp only
      by_cases hz : z = 0
      · subst hz; simp only
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx, Ne.symm hx]
      · rw [if_neg hz, Finset.sum_eq_single z⁻¹]
        · have hz1 : z⁻¹ ≠ 0 := inv_ne_zero hz
          simp only [if_neg hz1, inv_inv, ↓reduceIte]
          have hchi : D.chi β z⁻¹ * D.chi α (-z) = D.chi α (-1) * D.chi (α - β) z := by
            rw [neg_eq_neg_one_mul, chi_mul, chi_inv D β hz, sub_eq_add_neg, chi_add]; ring
          rw [hchi]
        · intro x _ hx
          by_cases hx0 : x = 0
          · simp [hx0]
          · have hne' : z ≠ x⁻¹ := fun h => hx (by rw [h, inv_inv])
            simp [hx0, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
  rw [matEntry_eq_sum_conj_mulVec]
  simp only [Matrix.mulVec, dotProduct, hmw]
  rw [Fintype.sum_option]
  have hnone0 : starRingEnd ℂ (D.psVec α (some none) none) * 0 = 0 := mul_zero _
  rw [hnone0, zero_add]
  have hsum_z : ∑ z : D.Fq, starRingEnd ℂ (D.psVec α (some none) (some z)) *
      (if z = 0 then 0 else D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹)) =
      (D.q - 1 : ℂ) * FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
        D.chi α (-1) * starRingEnd ℂ (D.gauss (α - β)) := by
    have hsplit : (∑ z : D.Fq, starRingEnd ℂ (D.psVec α (some none) (some z)) *
          (if z = 0 then 0 else D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹))) =
        ∑ z ∈ Finset.univ.filter (fun z : D.Fq => z ≠ 0),
          starRingEnd ℂ (D.psVec α (some none) (some z)) *
            (D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹)) := by
      have hs := Finset.sum_add_sum_compl (Finset.univ.filter (fun z : D.Fq => z ≠ 0))
        (fun z : D.Fq => starRingEnd ℂ (D.psVec α (some none) (some z)) *
          (if z = 0 then 0 else D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹)))
      have hcomp : (Finset.univ.filter (fun z : D.Fq => z ≠ 0))ᶜ = {0} := by ext z; simp
      rw [hcomp, Finset.sum_singleton, if_pos rfl, mul_zero, add_zero] at hs
      rw [← hs]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [if_neg (Finset.mem_filter.mp hz).2]
    rw [hsplit]
    have hterm : ∀ z ∈ Finset.univ.filter (fun z : D.Fq => z ≠ 0),
        starRingEnd ℂ (D.psVec α (some none) (some z)) *
          (D.chi α (-1) * D.chi (α - β) z * D.wVec α β (some z⁻¹)) =
        FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
          D.chi α (-1) * starRingEnd ℂ (D.gauss (α - β)) := by
      intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_filter.mp hz).2
      simp only [FieldData.psVec, FieldData.wVec, FieldData.vT]
      have hsub_sum : ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0),
          D.chi β t * D.chi (-α) t * (FieldData.isqrt D.q * starRingEnd ℂ (D.psi (t * z⁻¹))) =
          FieldData.isqrt D.q * D.chi (β - α) z * starRingEnd ℂ (D.gauss (α - β)) := by
        unfold FieldData.gauss FieldData.gaussG
        simp only [one_mul, map_sum, map_mul, chi_conj, neg_sub]
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun t => t * z⁻¹) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact mul_ne_zero ht (inv_ne_zero hz0)
        · intro t1 _ t2 _ h; exact mul_right_cancel₀ (inv_ne_zero hz0) h
        · intro u hu; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          refine ⟨u * z, by simpa using mul_ne_zero hu hz0, ?_⟩
          show (u * z) * z⁻¹ = u
          rw [mul_assoc, mul_inv_cancel₀ hz0, mul_one]
        · intro t _
          have hchi_t : D.chi β t * D.chi (-α) t = D.chi (β - α) (t * z⁻¹) * D.chi (β - α) z := by
            rw [← chi_mul, show t * z⁻¹ * z = t by rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]]
            rw [sub_eq_add_neg, chi_add]
          rw [hchi_t]; ring
      rw [hsub_sum]
      have hc1 : D.chi (α - β) z * D.chi (β - α) z = 1 := by
        rw [← chi_add, sub_add_sub_cancel, sub_self, chi_zero_lab D hz0]
      have hconj_isqrt : ∀ r : ℝ, starRingEnd ℂ (FieldData.isqrt r) = FieldData.isqrt r := fun r =>
        Complex.conj_ofReal _
      have hq1_r : (D.q : ℝ) - 1 = ((D.q - 1 : ℕ) : ℝ) := by push_cast [show 1 ≤ D.q by omega]; rfl
      rw [hconj_isqrt, hq1_r]
      calc FieldData.isqrt D.q * (D.chi α (-1) * D.chi (α - β) z *
              (FieldData.isqrt (D.q - 1 : ℕ) * (FieldData.isqrt D.q * D.chi (β - α) z *
                starRingEnd ℂ (D.gauss (α - β)))))
          = FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
              D.chi α (-1) * (D.chi (α - β) z * D.chi (β - α) z) * starRingEnd ℂ (D.gauss (α - β)) := by ring
        _ = FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
              D.chi α (-1) * starRingEnd ℂ (D.gauss (α - β)) := by rw [hc1, mul_one]
    have hconst := Finset.sum_congr rfl hterm
    have hcard : (Finset.univ.filter (fun z : D.Fq => z ≠ 0)).card = D.q - 1 := by
      have hs := Finset.card_add_card_compl (Finset.univ.filter (fun z : D.Fq => z ≠ 0))
      have hcomp : (Finset.univ.filter (fun z : D.Fq => z ≠ 0))ᶜ = {0} := by ext z; simp
      rw [hcomp, Finset.card_singleton, card_Fq] at hs
      omega
    rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    have hq1 : ((D.q - 1 : ℕ) : ℂ) = (D.q : ℂ) - 1 := by push_cast [show 1 ≤ D.q by omega]; rfl
    rw [hq1]; ring
  rw [hsum_z, gauss_conj]
  have hchi_tot : D.chi α (-1) * D.chi (α - β) (-1) = D.chi β (-1) := by
    rw [← chi_neg_one_symm D (α - β), neg_sub, ← chi_add, add_sub_cancel]
  have hq_pos : (0 : ℝ) < D.q := by positivity
  have hqp1_pos : (0 : ℝ) < D.q + 1 := by positivity
  have hpre_r : Real.sqrt (((D.q + 1 : ℕ) : ℝ) * D.q / (1 * 1 * (D.q - 1 : ℕ) * (D.q + 1))) =
      Real.sqrt D.q * (Real.sqrt (D.q - 1 : ℕ))⁻¹ := by
    push_cast
    rw [one_mul, one_mul, mul_comm (D.q + 1 : ℝ) D.q, mul_div_mul_right _ _ hqp1_pos.ne',
      Real.sqrt_div hq_pos.le, div_eq_mul_inv]
  rw [hpre_r]
  have hsq_m : ((D.q - 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ)) = 1 :=
    nat_mul_isqrt_sq (D.q - 1) (by omega)
  have hqm1_c : (D.q : ℂ) - 1 = ((D.q - 1 : ℕ) : ℂ) := by push_cast [show 1 ≤ D.q by omega]; rfl
  unfold zeta
  rw [show -(α - β) = β - α by ring]
  calc ((Real.sqrt D.q * (Real.sqrt (D.q - 1 : ℕ))⁻¹ : ℝ) : ℂ) *
          ((D.q - 1 : ℂ) * FieldData.isqrt D.q * FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt D.q *
            D.chi α (-1) * (D.chi (α - β) (-1) * D.gauss (β - α)))
      = ((Real.sqrt D.q : ℂ) * FieldData.isqrt D.q) *
          (((D.q - 1 : ℕ) : ℂ) * (FieldData.isqrt (D.q - 1 : ℕ) * FieldData.isqrt (D.q - 1 : ℕ))) *
          ((D.chi α (-1) * D.chi (α - β) (-1)) * D.gauss (β - α) * FieldData.isqrt D.q) := by
          simp only [FieldData.isqrt, hqm1_c, Complex.ofReal_inv]; push_cast; ring
    _ = 1 * 1 * (D.chi β (-1) * D.gauss (β - α) * FieldData.isqrt D.q) := by
          rw [sqrt_mul_isqrt D.q (by omega), hsq_m, hchi_tot]
    _ = D.chi β (-1) * D.gauss (β - α) / (Real.sqrt D.q : ℂ) := by
          simp only [FieldData.isqrt, one_mul, div_eq_mul_inv, Complex.ofReal_inv]

lemma zeta_conj (D : FieldData) (α β : D.Lab) : starRingEnd ℂ (zeta D α β) = zeta D β α := by
  unfold zeta
  simp only [map_div₀, map_mul, Complex.conj_ofReal, chi_conj, gauss_conj, neg_sub]
  have hchi : D.chi (-β) (-1) * D.chi (β - α) (-1) = D.chi α (-1) := by
    rw [chi_neg_one_symm D β, ← chi_neg_one_symm D (β - α), neg_sub, ← chi_add, add_sub_cancel]
  rw [← mul_assoc, hchi]

lemma A70_case3c (D : FieldData) (hq : 2 < D.q) (α β : D.Lab) (hlt : β.val < α.val) :
    A70 D (.inl (α, β)) (.inr (α + β)) (.inl (β, α)) true (.inr (.inr (.inl ⟨(β, α), hlt⟩))) =
      zeta D β α := by
  rw [A70.eq_def, if_pos rfl]; dsimp only
  have hB1 : Fintype.card (D.BBas (.inl (α, β))) = 1 := Fintype.card_unit
  have hB2 : Fintype.card (D.BBas (.inr (α + β))) = D.q - 1 := ZMod.card _
  have hbas : Fintype.card (D.Bas (.inr (.inr (.inl ⟨(β, α), hlt⟩)))) = D.q + 1 := by
    change Fintype.card (Option (Option D.Lab)) = D.q + 1
    rw [Fintype.card_option, Fintype.card_option, ZMod.card]; omega
  rw [hbas, hB1, hB2, sum_BBas_inl, tLab_inr_eq (add_comm β α)]
  have hne : (α, β) ≠ (β, α) := fun h => absurd (congrArg ZMod.val (congrArg Prod.fst h)) hlt.ne'
  simp only [utwW, ↓reduceIte, map_one, mul_one, one_mul, Rent, labMu, if_neg hne,
    show α + β = β + α from add_comm α β, FieldData.R, Nat.cast_one]
  rw [show D.psVec α (some (some β)) = D.wVec α β from rfl,
    ← matEntry_conj_of_hermitian _ (psModel_wGL_isHermitian D β α)]
  have h3 := congrArg (starRingEnd ℂ) (case3c_matEntry D hq α β (fun h => absurd (congrArg ZMod.val h) hlt.ne))
  simp only [one_mul, map_mul, Complex.conj_ofReal, zeta_conj] at h3
  exact h3

lemma A70_case4a (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    A70 D (.inr (2 * α)) (.inl (α, α)) (.inl (α, α)) true (.inr (.inl α)) = D.chi α (-1) := by
  rw [A70.eq_def, if_pos rfl]; dsimp only
  have hB1 : Fintype.card (D.BBas (.inr (2 * α))) = D.q - 1 := ZMod.card _
  have hB2 : Fintype.card (D.BBas (.inl (α, α))) = 1 := Fintype.card_unit
  have hbas : Fintype.card (D.Bas (.inr (.inl α))) = D.q := by
    change Fintype.card (Option D.Lab) = D.q
    rw [Fintype.card_option, ZMod.card]; omega
  rw [hbas, hB1, hB2]
  rw [sum_BBas_inr_single (α : D.BBas (.inr (2 * α))) _ (fun (P : D.Lab) hP => by
    have hne : (α, α) ≠ (2 * α - P, P) := fun h => hP (congrArg Prod.snd h).symm
    simp [utwW, hne])]
  simp only [tLab, ↓reduceIte, utwW, show (α, α) = (2 * α - α, α) by ext <;> [ring; rfl],
    map_one, mul_one, one_mul, Rent, labMu, two_mul, FieldData.R, Nat.cast_one]
  rw [show D.stVec α (some α) = D.wVec α α from rfl]
  have hc := case3a_matEntry D hq α
  simp only [one_mul] at hc ⊢
  exact hc

lemma A70_case4b (D : FieldData) (hq : 2 < D.q) (α β : D.Lab) (hlt : α.val < β.val) :
    A70 D (.inr (α + β)) (.inl (α, β)) (.inl (α, β)) true (.inr (.inr (.inl ⟨(α, β), hlt⟩))) = 1 := by
  rw [A70.eq_def, if_pos rfl]; dsimp only
  have hB1 : Fintype.card (D.BBas (.inr (α + β))) = D.q - 1 := ZMod.card _
  have hB2 : Fintype.card (D.BBas (.inl (α, β))) = 1 := Fintype.card_unit
  have hbas : Fintype.card (D.Bas (.inr (.inr (.inl ⟨(α, β), hlt⟩)))) = D.q + 1 := by
    change Fintype.card (Option (Option D.Lab)) = D.q + 1
    rw [Fintype.card_option, Fintype.card_option, ZMod.card]; omega
  rw [hbas, hB1, hB2]
  rw [sum_BBas_inr_single (β : D.BBas (.inr (α + β))) _ (fun (P : D.Lab) hP => by
    have hne : (α, β) ≠ (α + β - P, P) := fun h => hP (congrArg Prod.snd h).symm
    simp [utwW, hne])]
  simp only [tLab, ↓reduceIte, utwW, show (α, β) = (α + β - β, β) by ext <;> [ring; rfl],
    map_one, mul_one, one_mul, Rent, labMu, FieldData.R, Nat.cast_one]
  rw [show D.psVec β (some (some β)) = D.wVec β β from rfl]
  have hc := case3b_matEntry D hq α β
  simp only [one_mul] at hc ⊢
  exact hc

lemma A70_case4c (D : FieldData) (hq : 2 < D.q) (α β : D.Lab) (hlt : β.val < α.val) :
    A70 D (.inr (α + β)) (.inl (α, β)) (.inl (α, β)) true (.inr (.inr (.inl ⟨(β, α), hlt⟩))) =
      zeta D α β := by
  rw [A70.eq_def, if_pos rfl]; dsimp only
  have hB1 : Fintype.card (D.BBas (.inr (α + β))) = D.q - 1 := ZMod.card _
  have hB2 : Fintype.card (D.BBas (.inl (α, β))) = 1 := Fintype.card_unit
  have hbas : Fintype.card (D.Bas (.inr (.inr (.inl ⟨(β, α), hlt⟩)))) = D.q + 1 := by
    change Fintype.card (Option (Option D.Lab)) = D.q + 1
    rw [Fintype.card_option, Fintype.card_option, ZMod.card]; omega
  rw [hbas, hB1, hB2]
  have hne : (α, β) ≠ (β, α) := fun h => absurd (congrArg ZMod.val (congrArg Prod.fst h)) hlt.ne'
  rw [sum_BBas_inr_single (β : D.BBas (.inr (α + β))) _ (fun (P : D.Lab) hP => by
    have hneP : (α, β) ≠ (α + β - P, P) := fun h => hP (congrArg Prod.snd h).symm
    simp [utwW, hneP])]
  dsimp only [tLab, utwW]
  rw [show (α + β - β, β) = (α, β) by ext <;> [ring; rfl]]
  simp only [↓reduceIte, map_one, mul_one, one_mul, Rent, labMu, if_neg hne,
    show α + β = β + α from add_comm α β, FieldData.R, Nat.cast_one]
  rw [show D.psVec α (some (some β)) = D.wVec α β from rfl]
  have hc := case3c_matEntry D hq α β (fun h => absurd (congrArg ZMod.val h) hlt.ne)
  simp only [one_mul] at hc ⊢
  exact hc

def inDiagLab (D : FieldData) (x : InRegNonHard D) : Option D.Lab :=
  match x.1.1.1, x.1.1.2.2.2 with
  | .inl (α, β), _ => if α = β then some α else none
  | .inr _, .inl (α, β) => if α = β then some α else none
  | .inr _, .inr _ => none

def phaseBit (D : FieldData) (x : InRegNonHard D) : Bool :=
  match inDiagLab D x with
  | some α => decide (D.p ≠ 2) && α.val.testBit 0 && x.1.1.2.2.1
  | none => false

def isCaseA (D : FieldData) (x : InRegNonHard D) : Bool :=
  match x.1.1.1, x.1.1.2.2.2 with
  | .inl (α, β), .inl _ => decide (α = β)
  | _, _ => false

def dgateArg (D : FieldData) (x : InRegNonHard D) : D.Lab × Option D.Lab :=
  match x.1.1.1, x.1.1.2.2.2 with
  | .inl (α, β), .inr γ => if β.val < α.val then (γ, some β) else (0, none)
  | .inr γ, .inl (α, β) => if β.val < α.val then (γ, some α) else (0, none)
  | _, _ => (0, none)

def baseIrr (D : FieldData) (x : InRegNonHard D) : D.Irr :=
  match x.1.1.1, x.1.1.2.2.2 with
  | .inl (α, β), _ =>
      if h1 : α.val < β.val then .inr (.inr (.inl ⟨(α, β), h1⟩))
      else if h2 : β.val < α.val then .inr (.inr (.inl ⟨(β, α), h2⟩))
      else .inr (.inl α)
  | .inr _, .inl (α, β) =>
      if h1 : α.val < β.val then .inr (.inr (.inl ⟨(α, β), h1⟩))
      else if h2 : β.val < α.val then .inr (.inr (.inl ⟨(β, α), h2⟩))
      else .inr (.inl α)
  | .inr γ, .inr _ => .inl γ

def yBase (D : FieldData) (x : InRegNonHard D) : OutRegNonHard D :=
  ⟨(x.1.1.1, baseIrr D x, x.1.1.2.2.2), x.2⟩

def U_q (D : FieldData) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  Matrix.of fun i j =>
    let c : ℂ := (Real.sqrt ((D.q : ℝ) / ((D.q : ℝ) + 1)) : ℂ)
    let s : ℂ := (Real.sqrt (1 / ((D.q : ℝ) + 1)) : ℂ)
    match i 0, j 0 with
    | false, false => c
    | false, true => -s
    | true, false => s
    | true, true => c

lemma chi_neg_one_ite (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    D.chi α (-1) = if decide (D.p ≠ 2) && α.val.testBit 0 then (-1 : ℂ) else 1 := by
  rw [chi_neg_one_eq D hq α]
  by_cases hp : D.p ≠ 2 <;> by_cases hbit : α.val.testBit 0 <;> simp [hp, hbit]

lemma totalA_nonhard_entry (D : FieldData) (hq : 2 < D.q) (y : OutRegNonHard D) (x : InRegNonHard D) :
    (totalA D).submatrix Subtype.val Subtype.val y x =
      if y.1.1 = x.1.1.1 ∧ y.1.2.2 = x.1.1.2.2.2 then
        (if phaseBit D x then (-1 : ℂ) else 1) *
          (if isCaseA D x then
            (match y.1.2.1 with
            | .inr (.inl α) => if x.1.1.1 = .inl (α, α) then U_q D (fun _ => false) (fun _ => x.1.1.2.2.1) else 0
            | .inl α => if x.1.1.1 = .inl (α, α) then U_q D (fun _ => true) (fun _ => x.1.1.2.2.1) else 0
            | _ => 0)
          else
            if y.1.2.1 = baseIrr D x then
              (Dgate D (dgateArg D x).1) (dgateArg D x).2 (dgateArg D x).2
            else 0)
      else 0 := by
  haveI : NeZero (D.q - 1) := ⟨by omega⟩
  simp only [Matrix.submatrix_apply, totalA, Matrix.of_apply]
  by_cases heq : y.1.1 = x.1.1.1 ∧ y.1.2.2 = x.1.1.2.2.2
  · rw [if_pos heq, if_pos heq]
    rcases heq with ⟨hy1, hy2⟩
    rcases x with ⟨⟨⟨l, κ, ω, lt⟩, hx⟩, hnon⟩
    rcases y with ⟨⟨l', μ, lt'⟩, hynon⟩
    dsimp only at hy1 hy2 ⊢
    cases hy1; cases hy2
    cases l with
    | inr γ =>
      cases lt with
      | inr γ' => simp [isHardIn] at hnon
      | inl ab =>
        rcases ab with ⟨α, β⟩
        cases ω
        · simp [ValidIn] at hx
        · simp only [ValidIn] at hx
          rcases hx with ⟨ab', rfl, hsum, hlt'⟩
          subst hlt'
          dsimp only at hsum
          by_cases hαβ : α = β
          · subst hαβ
            have hγ : γ = 2 * α := by rw [← hsum, two_mul]
            subst hγ
            have hphase : (if phaseBit D ⟨⟨(.inr (2 * α), .inl (α, α), true, .inl (α, α)), hx⟩, hnon⟩ then (-1 : ℂ) else 1) =
                D.chi α (-1) := by
              simp [phaseBit, inDiagLab, chi_neg_one_ite D hq α]
            have hA : isCaseA D ⟨⟨(.inr (2 * α), .inl (α, α), true, .inl (α, α)), hx⟩, hnon⟩ = false := rfl
            have hd : dgateArg D ⟨⟨(.inr (2 * α), .inl (α, α), true, .inl (α, α)), hx⟩, hnon⟩ = (0, none) := by
              simp [dgateArg]
            have hb : baseIrr D ⟨⟨(.inr (2 * α), .inl (α, α), true, .inl (α, α)), hx⟩, hnon⟩ = .inr (.inl α) := by
              simp [baseIrr]
            rw [hA, if_neg Bool.false_ne_true, hd, hb]
            dsimp only [Dgate]
            rw [Matrix.diagonal_apply_eq]
            dsimp only
            rw [hphase]
            by_cases hμ : μ = .inr (.inl α)
            · subst hμ; rw [if_pos rfl, mul_one]; exact A70_case4a D hq α
            · rw [if_neg hμ, mul_zero]
              cases μ with
              | inl δ =>
                exact A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => by simp [labMu]
              | inr μ' =>
                refine A70_vanish_of_labMu_lt_none D _ _ _ _ _ fun Pt => ?_
                cases μ' with
                | inl δ =>
                  have hδα : δ ≠ α := fun h => hμ (by subst h; rfl)
                  simp [labMu, Prod.ext_iff, hδα.symm]
                | inr μ'' =>
                  cases μ'' with
                  | inl ab'' =>
                    rcases ab'' with ⟨⟨a, b⟩, hab⟩
                    have hne1 : (α, α) ≠ (a, b) := fun h => by
                      have ha : α = a := congrArg Prod.fst h
                      have hb' : α = b := congrArg Prod.snd h
                      exact hab.ne (by rw [← ha, ← hb'])
                    have hne2 : (α, α) ≠ (b, a) := fun h => by
                      have ha : α = b := congrArg Prod.fst h
                      have hb' : α = a := congrArg Prod.snd h
                      exact hab.ne (by rw [← ha, ← hb'])
                    simp [labMu, hne1, hne2]
                  | inr k => simp [labMu]
          · rcases lt_trichotomy α.val β.val with hlt1 | heqv | hlt2
            · have hphase : phaseBit D ⟨⟨(.inr γ, .inl (α, β), true, .inl (α, β)), hx⟩, hnon⟩ = false := by
                simp [phaseBit, inDiagLab, hαβ]
              have hA : isCaseA D ⟨⟨(.inr γ, .inl (α, β), true, .inl (α, β)), hx⟩, hnon⟩ = false := rfl
              have hd : dgateArg D ⟨⟨(.inr γ, .inl (α, β), true, .inl (α, β)), hx⟩, hnon⟩ = (0, none) := by
                simp [dgateArg, show ¬ (β.val < α.val) by omega]
              have hb : baseIrr D ⟨⟨(.inr γ, .inl (α, β), true, .inl (α, β)), hx⟩, hnon⟩ =
                  .inr (.inr (.inl ⟨(α, β), hlt1⟩)) := by
                simp [baseIrr, hlt1]
              rw [hphase, if_neg Bool.false_ne_true, one_mul, hA, if_neg Bool.false_ne_true, hd, hb]
              dsimp only [Dgate]
              rw [Matrix.diagonal_apply_eq]; dsimp only
              by_cases hμ : μ = .inr (.inr (.inl ⟨(α, β), hlt1⟩))
              · subst hμ; rw [if_pos rfl]
                have hc := A70_case4b D hq α β hlt1
                rwa [hsum] at hc
              · rw [if_neg hμ]
                refine A70_vanish_of_labMu_lt_none D _ _ _ _ _ fun Pt => ?_
                by_contra hne
                rcases labMu_inl_eq_cases D α β μ hne with ⟨h, _⟩ | ⟨hlt', hμ'⟩ | ⟨hlt', hμ'⟩
                · exact hαβ h
                · exact hμ hμ'
                · omega
            · exact absurd (ZMod.val_injective _ heqv) hαβ
            · have hphase : phaseBit D ⟨⟨(.inr γ, .inl (α, β), true, .inl (α, β)), hx⟩, hnon⟩ = false := by
                simp [phaseBit, inDiagLab, hαβ]
              have hA : isCaseA D ⟨⟨(.inr γ, .inl (α, β), true, .inl (α, β)), hx⟩, hnon⟩ = false := rfl
              have hd : dgateArg D ⟨⟨(.inr γ, .inl (α, β), true, .inl (α, β)), hx⟩, hnon⟩ = (γ, some α) := by
                simp [dgateArg, hlt2]
              have hb : baseIrr D ⟨⟨(.inr γ, .inl (α, β), true, .inl (α, β)), hx⟩, hnon⟩ =
                  .inr (.inr (.inl ⟨(β, α), hlt2⟩)) := by
                simp [baseIrr, show ¬ (α.val < β.val) by omega, hlt2]
              rw [hphase, if_neg Bool.false_ne_true, one_mul, hA, if_neg Bool.false_ne_true, hd, hb]
              by_cases hμ : μ = .inr (.inr (.inl ⟨(β, α), hlt2⟩))
              · rw [if_pos hμ]
                dsimp only [Dgate]; rw [Matrix.diagonal_apply_eq]; dsimp only
                have hsub : γ - α = β := by rw [← hsum, add_sub_cancel_left]
                rw [if_pos (by rw [hsub]; exact hαβ), hsub]
                subst hμ
                have hc := A70_case4c D hq α β hlt2
                rwa [hsum] at hc
              · rw [if_neg hμ]
                refine A70_vanish_of_labMu_lt_none D _ _ _ _ _ fun Pt => ?_
                by_contra hne
                rcases labMu_inl_eq_cases D α β μ hne with ⟨h, _⟩ | ⟨hlt', hμ'⟩ | ⟨hlt', hμ'⟩
                · exact hαβ h
                · omega
                · exact hμ hμ'
    | inl ab =>
      rcases ab with ⟨α, β⟩
      cases lt with
      | inr γ =>
        cases ω
        · simp [ValidIn] at hx
        · simp only [ValidIn] at hx
          rcases hx with ⟨ab', rfl, h1, hsum⟩
          subst h1
          dsimp only at hsum
          have hγ : α + β = γ := (add_comm α β).trans hsum
          by_cases hαβ : α = β
          · subst hαβ
            have hγ' : γ = 2 * α := by rw [← hγ, two_mul]
            subst hγ'
            have hphase : (if phaseBit D ⟨⟨(.inl (α, α), .inl (α, α), true, .inr (2 * α)), hx⟩, hnon⟩ then (-1 : ℂ) else 1) =
                D.chi α (-1) := by
              simp [phaseBit, inDiagLab, chi_neg_one_ite D hq α]
            have hA : isCaseA D ⟨⟨(.inl (α, α), .inl (α, α), true, .inr (2 * α)), hx⟩, hnon⟩ = false := rfl
            have hd : dgateArg D ⟨⟨(.inl (α, α), .inl (α, α), true, .inr (2 * α)), hx⟩, hnon⟩ = (0, none) := by
              simp [dgateArg]
            have hb : baseIrr D ⟨⟨(.inl (α, α), .inl (α, α), true, .inr (2 * α)), hx⟩, hnon⟩ = .inr (.inl α) := by
              simp [baseIrr]
            rw [hA, if_neg Bool.false_ne_true, hd, hb]
            dsimp only [Dgate]
            rw [Matrix.diagonal_apply_eq]; dsimp only
            rw [hphase]
            by_cases hμ : μ = .inr (.inl α)
            · subst hμ; rw [if_pos rfl, mul_one]; exact A70_case3a D hq α
            · rw [if_neg hμ, mul_zero]
              cases μ with
              | inl δ =>
                exact A70_vanish_of_labMu_lt_none D _ _ _ _ _ fun Pt => by simp [labMu]
              | inr μ' =>
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => ?_
                cases μ' with
                | inl δ =>
                  have hδα : δ ≠ α := fun h => hμ (by subst h; rfl)
                  simp [labMu, Prod.ext_iff, hδα.symm]
                | inr μ'' =>
                  cases μ'' with
                  | inl ab'' =>
                    rcases ab'' with ⟨⟨a, b⟩, hab⟩
                    have hne1 : (α, α) ≠ (a, b) := fun h => hab.ne (congrArg ZMod.val ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)))
                    have hne2 : (α, α) ≠ (b, a) := fun h => hab.ne (congrArg ZMod.val ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h)))
                    simp [labMu, hne1, hne2]
                  | inr k => simp [labMu]
          · rcases lt_trichotomy α.val β.val with hlt1 | heqv | hlt2
            · have hphase : phaseBit D ⟨⟨(.inl (α, β), .inl (β, α), true, .inr γ), hx⟩, hnon⟩ = false := by
                simp [phaseBit, inDiagLab, hαβ]
              have hA : isCaseA D ⟨⟨(.inl (α, β), .inl (β, α), true, .inr γ), hx⟩, hnon⟩ = false := rfl
              have hd : dgateArg D ⟨⟨(.inl (α, β), .inl (β, α), true, .inr γ), hx⟩, hnon⟩ = (0, none) := by
                simp [dgateArg, show ¬ (β.val < α.val) by omega]
              have hb : baseIrr D ⟨⟨(.inl (α, β), .inl (β, α), true, .inr γ), hx⟩, hnon⟩ =
                  .inr (.inr (.inl ⟨(α, β), hlt1⟩)) := by
                simp [baseIrr, hlt1]
              rw [hphase, if_neg Bool.false_ne_true, one_mul, hA, if_neg Bool.false_ne_true, hd, hb]
              dsimp only [Dgate]
              rw [Matrix.diagonal_apply_eq]; dsimp only
              by_cases hμ : μ = .inr (.inr (.inl ⟨(α, β), hlt1⟩))
              · subst hμ; rw [if_pos rfl]
                have hc := A70_case3b D hq α β hlt1
                rwa [hγ] at hc
              · rw [if_neg hμ]
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => ?_
                by_contra hne
                rcases labMu_inl_eq_cases D α β μ hne with ⟨h, _⟩ | ⟨hlt', hμ'⟩ | ⟨hlt', hμ'⟩
                · exact hαβ h
                · exact hμ hμ'
                · omega
            · exact absurd (ZMod.val_injective _ heqv) hαβ
            · have hphase : phaseBit D ⟨⟨(.inl (α, β), .inl (β, α), true, .inr γ), hx⟩, hnon⟩ = false := by
                simp [phaseBit, inDiagLab, hαβ]
              have hA : isCaseA D ⟨⟨(.inl (α, β), .inl (β, α), true, .inr γ), hx⟩, hnon⟩ = false := rfl
              have hd : dgateArg D ⟨⟨(.inl (α, β), .inl (β, α), true, .inr γ), hx⟩, hnon⟩ = (γ, some β) := by
                simp [dgateArg, hlt2]
              have hb : baseIrr D ⟨⟨(.inl (α, β), .inl (β, α), true, .inr γ), hx⟩, hnon⟩ =
                  .inr (.inr (.inl ⟨(β, α), hlt2⟩)) := by
                simp [baseIrr, show ¬ (α.val < β.val) by omega, hlt2]
              rw [hphase, if_neg Bool.false_ne_true, one_mul, hA, if_neg Bool.false_ne_true, hd, hb]
              by_cases hμ : μ = .inr (.inr (.inl ⟨(β, α), hlt2⟩))
              · rw [if_pos hμ]
                dsimp only [Dgate]; rw [Matrix.diagonal_apply_eq]; dsimp only
                have hsub : γ - β = α := by rw [← hγ, add_sub_cancel_right]
                rw [if_pos (by rw [hsub]; exact Ne.symm hαβ), hsub]
                subst hμ
                have hc := A70_case3c D hq α β hlt2
                rwa [hγ] at hc
              · rw [if_neg hμ]
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => ?_
                by_contra hne
                rcases labMu_inl_eq_cases D α β μ hne with ⟨h, _⟩ | ⟨hlt', hμ'⟩ | ⟨hlt', hμ'⟩
                · exact hαβ h
                · omega
                · exact hμ hμ'
      | inl ab' =>
        rcases ab' with ⟨α', β'⟩
        cases ω
        · simp only [ValidIn] at hx
          rcases hx with ⟨rfl, hlt'⟩
          have hα' : (α', β') = (α, β) := Sum.inl.inj hlt'
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hα'
          cases h1; cases h2
          by_cases hαβ : α = β
          · subst hαβ
            have hphase : phaseBit D ⟨⟨(.inl (α, α), .inl (α, α), false, .inl (α, α)), hx⟩, hnon⟩ = false := by
              simp [phaseBit, inDiagLab]
            have hA : isCaseA D ⟨⟨(.inl (α, α), .inl (α, α), false, .inl (α, α)), hx⟩, hnon⟩ = true := by
              simp [isCaseA]
            rw [hphase, if_neg Bool.false_ne_true, one_mul, hA, if_pos rfl]
            have hsb := (A70_small_blocks D).2.1 α
            cases μ with
            | inl δ =>
              dsimp only
              by_cases hδα : δ = α
              · subst hδα
                rw [if_pos rfl, U_q, Matrix.of_apply]; dsimp only
                exact hsb.2.1
              · rw [if_neg (fun h => hδα (congrArg Prod.fst (Sum.inl.inj h)).symm)]
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => by
                  simp [labMu, Prod.ext_iff, Ne.symm hδα]
            | inr μ' =>
              cases μ' with
              | inl δ =>
                dsimp only
                by_cases hδα : δ = α
                · subst hδα
                  rw [if_pos rfl, U_q, Matrix.of_apply]; dsimp only
                  exact hsb.1
                · rw [if_neg (fun h => hδα (congrArg Prod.fst (Sum.inl.inj h)).symm)]
                  refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => by
                    simp [labMu, Prod.ext_iff, Ne.symm hδα]
              | inr μ'' =>
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => ?_
                cases μ'' with
                | inl ab'' =>
                  rcases ab'' with ⟨⟨a, b⟩, hab⟩
                  have hne1 : (α, α) ≠ (a, b) := fun h => hab.ne (congrArg ZMod.val ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)))
                  have hne2 : (α, α) ≠ (b, a) := fun h => hab.ne (congrArg ZMod.val ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h)))
                  simp [labMu, hne1, hne2]
                | inr k => simp [labMu]
          · rcases lt_trichotomy α.val β.val with hlt1 | heqv | hlt2
            · have hphase : phaseBit D ⟨⟨(.inl (α, β), .inl (α, β), false, .inl (α, β)), hx⟩, hnon⟩ = false := by
                simp [phaseBit, inDiagLab, hαβ]
              have hA : isCaseA D ⟨⟨(.inl (α, β), .inl (α, β), false, .inl (α, β)), hx⟩, hnon⟩ = false := by
                simp [isCaseA, hαβ]
              have hd : dgateArg D ⟨⟨(.inl (α, β), .inl (α, β), false, .inl (α, β)), hx⟩, hnon⟩ = (0, none) := rfl
              have hb : baseIrr D ⟨⟨(.inl (α, β), .inl (α, β), false, .inl (α, β)), hx⟩, hnon⟩ =
                  .inr (.inr (.inl ⟨(α, β), hlt1⟩)) := by
                simp [baseIrr, hlt1]
              rw [hphase, if_neg Bool.false_ne_true, one_mul, hA, if_neg Bool.false_ne_true, hd, hb]
              dsimp only [Dgate]
              rw [Matrix.diagonal_apply_eq]; dsimp only
              by_cases hμ : μ = .inr (.inr (.inl ⟨(α, β), hlt1⟩))
              · subst hμ; rw [if_pos rfl]; exact ((A70_small_blocks D).1 α β hlt1).1
              · rw [if_neg hμ]
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => ?_
                by_contra hne
                rcases labMu_inl_eq_cases D α β μ hne with ⟨h, _⟩ | ⟨hlt', hμ'⟩ | ⟨hlt', hμ'⟩
                · exact hαβ h
                · exact hμ hμ'
                · omega
            · exact absurd (ZMod.val_injective _ heqv) hαβ
            · have hphase : phaseBit D ⟨⟨(.inl (α, β), .inl (α, β), false, .inl (α, β)), hx⟩, hnon⟩ = false := by
                simp [phaseBit, inDiagLab, hαβ]
              have hA : isCaseA D ⟨⟨(.inl (α, β), .inl (α, β), false, .inl (α, β)), hx⟩, hnon⟩ = false := by
                simp [isCaseA, hαβ]
              have hd : dgateArg D ⟨⟨(.inl (α, β), .inl (α, β), false, .inl (α, β)), hx⟩, hnon⟩ = (0, none) := rfl
              have hb : baseIrr D ⟨⟨(.inl (α, β), .inl (α, β), false, .inl (α, β)), hx⟩, hnon⟩ =
                  .inr (.inr (.inl ⟨(β, α), hlt2⟩)) := by
                simp [baseIrr, show ¬ (α.val < β.val) by omega, hlt2]
              rw [hphase, if_neg Bool.false_ne_true, one_mul, hA, if_neg Bool.false_ne_true, hd, hb]
              dsimp only [Dgate]
              rw [Matrix.diagonal_apply_eq]; dsimp only
              by_cases hμ : μ = .inr (.inr (.inl ⟨(β, α), hlt2⟩))
              · subst hμ; rw [if_pos rfl]; exact A70_case1c D α β hlt2
              · rw [if_neg hμ]
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => ?_
                by_contra hne
                rcases labMu_inl_eq_cases D α β μ hne with ⟨h, _⟩ | ⟨hlt', hμ'⟩ | ⟨hlt', hμ'⟩
                · exact hαβ h
                · omega
                · exact hμ hμ'
        · simp only [ValidIn] at hx
          rcases hx with ⟨ab', rfl, h1, h2⟩
          subst h1
          have hpair : (α', β') = (β, α) := h2.symm
          obtain ⟨h1', h2'⟩ := Prod.ext_iff.mp hpair
          cases h1'; cases h2'
          by_cases hαβ : α = β
          · subst hαβ
            have hphase : (if phaseBit D ⟨⟨(.inl (α, α), .inl (α, α), true, .inl (α, α)), hx⟩, hnon⟩ then (-1 : ℂ) else 1) =
                D.chi α (-1) := by
              simp [phaseBit, inDiagLab, chi_neg_one_ite D hq α]
            have hA : isCaseA D ⟨⟨(.inl (α, α), .inl (α, α), true, .inl (α, α)), hx⟩, hnon⟩ = true := by
              simp [isCaseA]
            rw [hA, if_pos rfl, hphase]
            have hsb := (A70_small_blocks D).2.1 α
            cases μ with
            | inl δ =>
              dsimp only
              by_cases hδα : δ = α
              · subst hδα
                rw [if_pos rfl, U_q, Matrix.of_apply]; dsimp only
                exact hsb.2.2.2
              · rw [if_neg (fun h => hδα (congrArg Prod.fst (Sum.inl.inj h)).symm), mul_zero]
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => by
                  simp [labMu, Prod.ext_iff, Ne.symm hδα]
            | inr μ' =>
              cases μ' with
              | inl δ =>
                dsimp only
                by_cases hδα : δ = α
                · subst hδα
                  rw [if_pos rfl, U_q, Matrix.of_apply]; dsimp only
                  rw [hsb.2.2.1]; ring
                · rw [if_neg (fun h => hδα (congrArg Prod.fst (Sum.inl.inj h)).symm), mul_zero]
                  refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => by
                    simp [labMu, Prod.ext_iff, Ne.symm hδα]
              | inr μ'' =>
                rw [mul_zero]
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => ?_
                cases μ'' with
                | inl ab'' =>
                  rcases ab'' with ⟨⟨a, b⟩, hab⟩
                  have hne1 : (α, α) ≠ (a, b) := fun h => hab.ne (congrArg ZMod.val ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)))
                  have hne2 : (α, α) ≠ (b, a) := fun h => hab.ne (congrArg ZMod.val ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h)))
                  simp [labMu, hne1, hne2]
                | inr k => simp [labMu]
          · rcases lt_trichotomy α.val β.val with hlt1 | heqv | hlt2
            · have hphase : phaseBit D ⟨⟨(.inl (α, β), .inl (β, α), true, .inl (β, α)), hx⟩, hnon⟩ = false := by
                simp [phaseBit, inDiagLab, hαβ]
              have hA : isCaseA D ⟨⟨(.inl (α, β), .inl (β, α), true, .inl (β, α)), hx⟩, hnon⟩ = false := by
                simp [isCaseA, hαβ]
              have hd : dgateArg D ⟨⟨(.inl (α, β), .inl (β, α), true, .inl (β, α)), hx⟩, hnon⟩ = (0, none) := rfl
              have hb : baseIrr D ⟨⟨(.inl (α, β), .inl (β, α), true, .inl (β, α)), hx⟩, hnon⟩ =
                  .inr (.inr (.inl ⟨(α, β), hlt1⟩)) := by
                simp [baseIrr, hlt1]
              rw [hphase, if_neg Bool.false_ne_true, one_mul, hA, if_neg Bool.false_ne_true, hd, hb]
              dsimp only [Dgate]
              rw [Matrix.diagonal_apply_eq]; dsimp only
              by_cases hμ : μ = .inr (.inr (.inl ⟨(α, β), hlt1⟩))
              · subst hμ; rw [if_pos rfl]; exact ((A70_small_blocks D).1 α β hlt1).2
              · rw [if_neg hμ]
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => ?_
                by_contra hne
                rcases labMu_inl_eq_cases D α β μ hne with ⟨h, _⟩ | ⟨hlt', hμ'⟩ | ⟨hlt', hμ'⟩
                · exact hαβ h
                · exact hμ hμ'
                · omega
            · exact absurd (ZMod.val_injective _ heqv) hαβ
            · have hphase : phaseBit D ⟨⟨(.inl (α, β), .inl (β, α), true, .inl (β, α)), hx⟩, hnon⟩ = false := by
                simp [phaseBit, inDiagLab, hαβ]
              have hA : isCaseA D ⟨⟨(.inl (α, β), .inl (β, α), true, .inl (β, α)), hx⟩, hnon⟩ = false := by
                simp [isCaseA, hαβ]
              have hd : dgateArg D ⟨⟨(.inl (α, β), .inl (β, α), true, .inl (β, α)), hx⟩, hnon⟩ = (0, none) := rfl
              have hb : baseIrr D ⟨⟨(.inl (α, β), .inl (β, α), true, .inl (β, α)), hx⟩, hnon⟩ =
                  .inr (.inr (.inl ⟨(β, α), hlt2⟩)) := by
                simp [baseIrr, show ¬ (α.val < β.val) by omega, hlt2]
              rw [hphase, if_neg Bool.false_ne_true, one_mul, hA, if_neg Bool.false_ne_true, hd, hb]
              dsimp only [Dgate]
              rw [Matrix.diagonal_apply_eq]; dsimp only
              by_cases hμ : μ = .inr (.inr (.inl ⟨(β, α), hlt2⟩))
              · subst hμ; rw [if_pos rfl]; exact A70_case2c D α β hlt2
              · rw [if_neg hμ]
                refine A70_vanish_of_labMu_l_none D _ _ _ _ _ fun P => ?_
                by_contra hne
                rcases labMu_inl_eq_cases D α β μ hne with ⟨h, _⟩ | ⟨hlt', hμ'⟩ | ⟨hlt', hμ'⟩
                · exact hαβ h
                · omega
                · exact hμ hμ'
  · rw [if_neg heq, if_neg heq]

end GL2QFT_TotalANonHardEntry_Aux

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity GL2QFT_TotalANonHardEntry_Aux in
theorem solution (D : FieldData) (hq : 2 < D.q) (y : OutRegNonHard D) (x : InRegNonHard D) :
    let inDiagLab : Option D.Lab :=
      match x.1.1.1, x.1.1.2.2.2 with
      | .inl (α, β), _ => if α = β then some α else none
      | .inr _, .inl (α, β) => if α = β then some α else none
      | .inr _, .inr _ => none
    let phaseBit : Bool :=
      match inDiagLab with
      | some α => decide (D.p ≠ 2) && α.val.testBit 0 && x.1.1.2.2.1
      | none => false
    let isCaseA : Bool :=
      match x.1.1.1, x.1.1.2.2.2 with
      | .inl (α, β), .inl _ => decide (α = β)
      | _, _ => false
    let dgateArg : D.Lab × Option D.Lab :=
      match x.1.1.1, x.1.1.2.2.2 with
      | .inl (α, β), .inr γ => if β.val < α.val then (γ, some β) else (0, none)
      | .inr γ, .inl (α, β) => if β.val < α.val then (γ, some α) else (0, none)
      | _, _ => (0, none)
    let baseIrr : D.Irr :=
      match x.1.1.1, x.1.1.2.2.2 with
      | .inl (α, β), _ =>
          if h1 : α.val < β.val then .inr (.inr (.inl ⟨(α, β), h1⟩))
          else if h2 : β.val < α.val then .inr (.inr (.inl ⟨(β, α), h2⟩))
          else .inr (.inl α)
      | .inr _, .inl (α, β) =>
          if h1 : α.val < β.val then .inr (.inr (.inl ⟨(α, β), h1⟩))
          else if h2 : β.val < α.val then .inr (.inr (.inl ⟨(β, α), h2⟩))
          else .inr (.inl α)
      | .inr γ, .inr _ => .inl γ
    let c : ℂ := (Real.sqrt ((D.q : ℝ) / ((D.q : ℝ) + 1)) : ℂ)
    let s : ℂ := (Real.sqrt (1 / ((D.q : ℝ) + 1)) : ℂ)
    let Uq : Matrix (Qubits 1) (Qubits 1) ℂ := Matrix.of fun i j =>
      match i 0, j 0 with
      | false, false => c | false, true => -s | true, false => s | true, true => c
    (totalA D).submatrix Subtype.val Subtype.val y x =
      if y.1.1 = x.1.1.1 ∧ y.1.2.2 = x.1.1.2.2.2 then
        (if phaseBit then (-1 : ℂ) else 1) *
          (if isCaseA then
            (match y.1.2.1 with
            | .inr (.inl α) => if x.1.1.1 = .inl (α, α) then Uq (fun _ => false) (fun _ => x.1.1.2.2.1) else 0
            | .inl α => if x.1.1.1 = .inl (α, α) then Uq (fun _ => true) (fun _ => x.1.1.2.2.1) else 0
            | _ => 0)
          else
            if y.1.2.1 = baseIrr then
              (Dgate D dgateArg.1) dgateArg.2 dgateArg.2
            else 0)
      else 0 :=
  totalA_nonhard_entry D hq y x
