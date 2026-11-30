-- Prove2me | solution 1 for GL2QFT.Circuits.excNormal_closedForm
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T03:09:56.196167+00:00
-- url     : https://prove2.me/submissions/59f0c9d3-a8c1-4c73-af70-8e6e9505c71f

import Definitions.hex_91.hex_45.Def_GL2QFT_Circuits_ExceptionalSpectrum

/-! The trace-fibre argument and character lemmas adapt dmitry’s proof on
Prove2Me of GL2QFT.Supplement.theorem_6_27 (Apache-2.0). -/
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional GL2QFT.FieldData
  GL2QFT.Supplement GL2QFT.Supplement.AGammaGates QAlgorithms
open scoped Matrix ComplexConjugate
namespace ExceptionalSigns

private lemma q_pos (D : FieldData) : 0 < D.q := by
  have := D.one_lt_q
  omega

private lemma q_sq_sub_one_ne_zero (D : FieldData) : D.q ^ 2 - 1 ≠ 0 := by
  have hq : 1 < D.q := D.one_lt_q
  have hq2 : 4 ≤ D.q ^ 2 := by nlinarith
  omega

private lemma finrank_fq (D : FieldData) : Module.finrank (ZMod D.p) D.Fq = D.r := by
  have h := (AdjoinRoot.powerBasis' D.f_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.f_deg] at h

private lemma finrank_fq2 (D : FieldData) : Module.finrank D.Fq D.Fq2 = 2 := by
  have h := (AdjoinRoot.powerBasis' D.F_monic).finrank
  rwa [AdjoinRoot.powerBasis'_dim, D.F_deg] at h

private lemma card_fq (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod D.p) (V := D.Fq),
    Nat.card_zmod, finrank_fq, FieldData.q]

private lemma natCard_fq (D : FieldData) : Nat.card D.Fq = D.q := by
  rw [← Fintype.card_eq_nat_card, card_fq]

private lemma card_fq2 (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := D.Fq) (V := D.Fq2),
    natCard_fq, finrank_fq2]

private lemma natCard_fq2 (D : FieldData) : Nat.card D.Fq2 = D.q ^ 2 := by
  rw [← Fintype.card_eq_nat_card, card_fq2]

private lemma charP_fq (D : FieldData) : CharP D.Fq D.p := by
  have : Fact D.p.Prime := ⟨D.hp⟩
  exact (Algebra.charP_iff (ZMod D.p) D.Fq D.p).mp (ZMod.charP D.p)

private lemma charP_fq2 (D : FieldData) : CharP D.Fq2 D.p := by
  have : CharP D.Fq D.p := charP_fq D
  exact (Algebra.charP_iff D.Fq D.Fq2 D.p).mp this

private lemma fq_isDomain (D : FieldData) : IsDomain D.Fq :=
  AdjoinRoot.isDomain_of_prime D.f_irr.prime

private lemma fq2_isDomain (D : FieldData) : IsDomain D.Fq2 :=
  have := fq_isDomain D
  AdjoinRoot.isDomain_of_prime D.F_irr.prime

private lemma fq2_pow_ne_zero (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) (n : ℕ) : z ^ n ≠ 0 := by
  have := fq2_isDomain D
  exact pow_ne_zero n hz

private lemma fq_pow_q (D : FieldData) (x : D.Fq) : x ^ D.q = x := by
  simpa [card_fq D] using FiniteField.pow_card x

private def fq2Frob (D : FieldData) : D.Fq2 →+* D.Fq2 :=
  letI : CharP D.Fq2 D.p := charP_fq2 D
  (frobenius D.Fq2 D.p) ^ D.r

private lemma fq2Frob_apply (D : FieldData) (z : D.Fq2) : fq2Frob D z = z ^ D.q := by
  have : CharP D.Fq2 D.p := charP_fq2 D
  simp [fq2Frob, iterate_frobenius, FieldData.q]

private lemma field_div_zero {K : Type*} [Field K] (a : K) : a / 0 = 0 := div_zero a

private lemma field_zero_pow {K : Type*} [Field K] {n : ℕ} (hn : n ≠ 0) : (0 : K) ^ n = 0 :=
  zero_pow hn

private lemma field_div_eq_one_iff_eq {K : Type*} [Field K] {a b : K} (hb : b ≠ 0) :
    a / b = 1 ↔ a = b :=
  div_eq_one_iff_eq hb

private lemma fq2_div_pow_q (D : FieldData) (z w : D.Fq2) :
    (z / w) ^ D.q = z ^ D.q / w ^ D.q := by
  by_cases hw : w = 0
  · subst hw; rw [field_div_zero, field_zero_pow (q_pos D).ne', field_div_zero]
  · have hwq : w ^ D.q ≠ 0 := fq2_pow_ne_zero D hw D.q
    apply mul_right_cancel₀ hwq
    rw [div_mul_cancel₀ _ hwq, ← fq2Frob_apply, ← fq2Frob_apply, ← fq2Frob_apply,
      ← (fq2Frob D).map_mul, div_mul_cancel₀ _ hw]

private lemma field_div_eq_div_iff {K : Type*} [Field K] {a b c d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) : a / b = c / d ↔ a * d = c * b :=
  div_eq_div_iff hb hd

private lemma field_neg_div_neg {K : Type*} [Field K] (a b : K) : -a / -b = a / b :=
  neg_div_neg_eq a b

private lemma algebraMap_tr (D : FieldData) (z : D.Fq2) :
    algebraMap D.Fq D.Fq2 (D.tr z) = z + z ^ D.q := by
  have h := FiniteField.algebraMap_trace_eq_sum_pow D.Fq D.Fq2 z
  rw [finrank_fq2, natCard_fq, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [FieldData.tr] using h

private lemma algebraMap_nrm (D : FieldData) (z : D.Fq2) :
    algebraMap D.Fq D.Fq2 (D.nrm z) = z ^ (D.q + 1) := by
  have h := FiniteField.algebraMap_norm_eq_pow_sum D.Fq D.Fq2 z
  rw [finrank_fq2, natCard_fq, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [FieldData.nrm, add_comm] using h

private lemma algebraMap_gen (D : FieldData) :
    algebraMap D.Fq D.Fq2 D.gen = D.h ^ (D.q + 1) := by
  simpa [FieldData.gen, FieldData.nrm] using algebraMap_nrm D D.h

private lemma fq2_pow_q_eq_self_iff (D : FieldData) (z : D.Fq2) :
    z ^ D.q = z ↔ z ∈ Set.range (algebraMap D.Fq D.Fq2) := by
  have := fq2_isDomain D
  constructor
  · intro hz
    let P : Polynomial D.Fq2 := Polynomial.X ^ D.q - Polynomial.X
    have hq : 1 < D.q := D.one_lt_q
    have hP_deg : P.natDegree = D.q := by
      have hlt : (Polynomial.X : Polynomial D.Fq2).natDegree <
          (Polynomial.X ^ D.q : Polynomial D.Fq2).natDegree := by
        simpa using hq
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hP_deg
      omega
    let S : Finset D.Fq2 := Finset.univ.image (algebraMap D.Fq D.Fq2)
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨x, _, rfl⟩ := hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X,
        ← map_pow, fq_pow_q, sub_self]
    have hS_card : S.card = D.q := by
      rw [Finset.card_image_of_injective _ (FaithfulSMul.algebraMap_injective D.Fq D.Fq2),
        Finset.card_univ, card_fq]
    have hroots_card : P.roots.toFinset.card ≤ D.q := by
      calc P.roots.toFinset.card
          ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = D.q := hP_deg
    have heq : P.roots.toFinset = S :=
      (Finset.eq_of_subset_of_card_le hS_sub (hroots_card.trans hS_card.symm.le)).symm
    have hz_mem : z ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X, hz, sub_self]
    rw [heq, Finset.mem_image] at hz_mem
    obtain ⟨x, _, hx⟩ := hz_mem
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    rw [← map_pow, fq_pow_q]

private lemma h_ne_zero (D : FieldData) : D.h ≠ 0 := by
  intro hz
  have h1 : orderOf D.h = D.q ^ 2 - 1 := D.h_order
  rw [hz, orderOf_zero] at h1
  have h2 := q_sq_sub_one_ne_zero D
  change (0 : ℕ) = D.q ^ 2 - 1 at h1
  exact h2 h1.symm

private lemma orderOf_gen (D : FieldData) : orderOf D.gen = D.q - 1 := by
  have hinj : Function.Injective (algebraMap D.Fq D.Fq2) :=
    FaithfulSMul.algebraMap_injective D.Fq D.Fq2
  have h1 : orderOf D.gen = orderOf ((algebraMap D.Fq D.Fq2).toMonoidHom D.gen) :=
    (orderOf_injective (algebraMap D.Fq D.Fq2).toMonoidHom hinj D.gen).symm
  rw [h1, RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_mk]
  change orderOf (algebraMap D.Fq D.Fq2 D.gen) = D.q - 1
  rw [algebraMap_gen, orderOf_pow' D.h (by omega), D.h_order]
  change (D.q ^ 2 - 1) / Nat.gcd (D.q ^ 2 - 1) (D.q + 1) = D.q - 1
  have hfac : D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
    have hq := D.one_lt_q
    zify [hq.le, show 1 ≤ D.q ^ 2 by nlinarith]
    ring
  rw [hfac, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by omega)]

private lemma gen_ne_zero (D : FieldData) : D.gen ≠ 0 := by
  intro hz
  have h1 := orderOf_gen D
  rw [hz, orderOf_zero] at h1
  have hq := D.one_lt_q
  omega

private lemma exists_h_pow (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) :
    ∃ n : ℕ, D.h ^ n = z := by
  let hu : D.Fq2ˣ := Units.mk0 D.h (h_ne_zero D)
  let zu : D.Fq2ˣ := Units.mk0 z hz
  have hord : orderOf hu = D.q ^ 2 - 1 := by
    rw [← orderOf_units, show (hu : D.Fq2) = D.h from rfl, D.h_order]
    rfl
  have hcard : Nat.card D.Fq2ˣ = D.q ^ 2 - 1 := by
    calc Nat.card D.Fq2ˣ = Nat.card D.Fq2 - 1 := by convert Nat.card_units D.Fq2
      _ = D.q ^ 2 - 1 := by rw [natCard_fq2]
  have htop : Subgroup.zpowers hu = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  have hmem : zu ∈ Subgroup.zpowers hu := htop ▸ Subgroup.mem_top zu
  obtain ⟨k, hk⟩ := hmem
  have hq : 1 < D.q := D.one_lt_q
  have hq2 : 4 ≤ D.q ^ 2 := by nlinarith
  have hpos : (0 : ℤ) < orderOf hu := by rw [hord]; omega
  let m : ℕ := Int.toNat (k % (orderOf hu : ℤ))
  have hm : (m : ℤ) = k % (orderOf hu : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  refine ⟨m, ?_⟩
  have hn : hu ^ m = zu := by
    rw [← zpow_natCast, hm]
    calc hu ^ (k % (orderOf hu : ℤ))
        = hu ^ (k % (orderOf hu : ℤ)) * (hu ^ (orderOf hu : ℤ)) ^ (k / (orderOf hu : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one hu, one_zpow, mul_one]
      _ = hu ^ (k % (orderOf hu : ℤ) + (orderOf hu : ℤ) * (k / (orderOf hu : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
      _ = hu ^ k := by rw [Int.emod_add_mul_ediv]
      _ = zu := hk
  exact congrArg Units.val hn

private lemma exists_gen_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    ∃ n : ℕ, D.gen ^ n = x := by
  let gu : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  let xu : D.Fqˣ := Units.mk0 x hx
  have hord : orderOf gu = D.q - 1 := by
    rw [← orderOf_units, show (gu : D.Fq) = D.gen from rfl, orderOf_gen]
  have hcard : Nat.card D.Fqˣ = D.q - 1 := by
    rw [Nat.card_units, natCard_fq]
  have htop : Subgroup.zpowers gu = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
  have hmem : xu ∈ Subgroup.zpowers gu := htop ▸ Subgroup.mem_top xu
  obtain ⟨k, hk⟩ := hmem
  have hq : 1 < D.q := D.one_lt_q
  have hpos : (0 : ℤ) < orderOf gu := by rw [hord]; omega
  let m : ℕ := Int.toNat (k % (orderOf gu : ℤ))
  have hm : (m : ℤ) = k % (orderOf gu : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')
  refine ⟨m, ?_⟩
  have hn : gu ^ m = xu := by
    rw [← zpow_natCast, hm]
    calc gu ^ (k % (orderOf gu : ℤ))
        = gu ^ (k % (orderOf gu : ℤ)) * (gu ^ (orderOf gu : ℤ)) ^ (k / (orderOf gu : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one gu, one_zpow, mul_one]
      _ = gu ^ (k % (orderOf gu : ℤ) + (orderOf gu : ℤ) * (k / (orderOf gu : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
      _ = gu ^ k := by rw [Int.emod_add_mul_ediv]
      _ = xu := hk
  exact congrArg Units.val hn

private lemma gen_pow_dlog (D : FieldData) {x : D.Fq} (hx : x ≠ 0) :
    D.gen ^ D.dlog x = x := by
  have h := exists_gen_pow D hx
  simpa [FieldData.dlog, dif_pos h] using Nat.find_spec h

private lemma h_pow_dlog2 (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) :
    D.h ^ D.dlog2 z = z := by
  have h := exists_h_pow D hz
  simpa [FieldData.dlog2, dif_pos h] using Nat.find_spec h

private lemma dlog_modEq_of_pow (D : FieldData) {x : D.Fq} (hx : x ≠ 0) {n : ℕ}
    (hn : D.gen ^ n = x) : D.dlog x ≡ n [MOD (D.q - 1)] := by
  let gu : D.Fqˣ := Units.mk0 D.gen (gen_ne_zero D)
  have hpow : gu ^ D.dlog x = gu ^ n := by
    ext; simp [gu, gen_pow_dlog D hx, hn]
  have hord : orderOf gu = D.q - 1 := by
    rw [← orderOf_units, show (gu : D.Fq) = D.gen from rfl, orderOf_gen]
  rwa [pow_eq_pow_iff_modEq, hord] at hpow

private lemma dlog2_modEq_of_pow (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) {n : ℕ}
    (hn : D.h ^ n = z) : D.dlog2 z ≡ n [MOD (D.q ^ 2 - 1)] := by
  let hu : D.Fq2ˣ := Units.mk0 D.h (h_ne_zero D)
  have hpow : hu ^ D.dlog2 z = hu ^ n := by
    ext; simp [hu, h_pow_dlog2 D hz, hn]
  have hord : orderOf hu = D.q ^ 2 - 1 := by
    rw [← orderOf_units, show (hu : D.Fq2) = D.h from rfl, D.h_order]
    rfl
  rwa [pow_eq_pow_iff_modEq, hord] at hpow

private lemma dlog_one (D : FieldData) : D.dlog 1 = 0 := by
  have h := exists_gen_pow D (one_ne_zero : (1 : D.Fq) ≠ 0)
  simp only [FieldData.dlog, dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (pow_zero D.gen))

private lemma dlog2_one (D : FieldData) : D.dlog2 1 = 0 := by
  have h := exists_h_pow D (one_ne_zero : (1 : D.Fq2) ≠ 0)
  simp only [FieldData.dlog2, dif_pos h]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h (pow_zero D.h))

private lemma dlog_gen (D : FieldData) (hq : 2 < D.q) : D.dlog D.gen = 1 := by
  have hne := gen_ne_zero D
  have h := exists_gen_pow D hne
  have hle : Nat.find h ≤ 1 := Nat.find_min' h (pow_one D.gen)
  have hne0 : Nat.find h ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec h
    rw [h0, pow_zero] at hspec
    have hord := orderOf_gen D
    rw [← hspec, orderOf_one] at hord
    change 1 = D.p ^ D.r - 1 at hord
    rw [← FieldData.q] at hord
    omega
  simp only [FieldData.dlog, dif_pos h]
  omega

private lemma dlog2_h (D : FieldData) : D.dlog2 D.h = 1 := by
  have hne := h_ne_zero D
  have h := exists_h_pow D hne
  have hle : Nat.find h ≤ 1 := Nat.find_min' h (pow_one D.h)
  have hne0 : Nat.find h ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec h
    rw [h0, pow_zero] at hspec
    have hord := D.h_order
    rw [← hspec, orderOf_one] at hord
    have h2 := q_sq_sub_one_ne_zero D
    change 1 = (D.p ^ D.r) ^ 2 - 1 at hord
    rw [← FieldData.q] at hord
    have hq : 1 < D.q := D.one_lt_q
    have hq2 : 4 ≤ D.q ^ 2 := by nlinarith
    omega
  simp only [FieldData.dlog2, dif_pos h]
  omega

private lemma exp_two_pi_I_div_eq_of_modEq {n a b : ℕ} (hn : n ≠ 0) (h : a ≡ b [MOD n]) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (n : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp h
  have hbc : (b : ℂ) = (a : ℂ) + (k : ℂ) * (n : ℂ) := by
    have := congrArg (fun t : ℤ => (t : ℂ)) hk
    push_cast at this
    linear_combination this
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  rw [hbc]
  field_simp
  push_cast
  ring

private lemma chi_zero_right (D : FieldData) (α : D.Lab) : D.chi α 0 = 0 := by
  simp [FieldData.chi]

private lemma chi_one_right (D : FieldData) (α : D.Lab) : D.chi α 1 = 1 := by
  simp [FieldData.chi, dlog_one]

private lemma chi_zero_left (D : FieldData) {x : D.Fq} (hx : x ≠ 0) : D.chi 0 x = 1 := by
  simp [FieldData.chi, hx]

private lemma chi_mul (D : FieldData) (α : D.Lab) (x y : D.Fq) :
    D.chi α (x * y) = D.chi α x * D.chi α y := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  by_cases hy : y = 0
  · subst hy; simp [chi_zero_right]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [FieldData.chi, if_neg hx, if_neg hy, if_neg hxy, ← Complex.exp_add]
  have hmod : D.dlog (x * y) ≡ D.dlog x + D.dlog y [MOD (D.q - 1)] :=
    dlog_modEq_of_pow D hxy (by rw [pow_add, gen_pow_dlog D hx, gen_pow_dlog D hy])
  have hmod' : α.val * D.dlog (x * y) ≡ α.val * D.dlog x + α.val * D.dlog y [MOD (D.q - 1)] := by
    simpa [mul_add] using hmod.mul_left α.val
  have hq : D.q - 1 ≠ 0 := by have := D.one_lt_q; omega
  rw [exp_two_pi_I_div_eq_of_modEq hq hmod']
  congr 1
  push_cast
  ring

private lemma chi_add_lab (D : FieldData) (α β : D.Lab) (x : D.Fq) :
    D.chi (α + β) x = D.chi α x * D.chi β x := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  simp only [FieldData.chi, if_neg hx, ← Complex.exp_add]
  have hmod : (α + β).val ≡ α.val + β.val [MOD (D.q - 1)] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _
  have hmod' : (α + β).val * D.dlog x ≡ α.val * D.dlog x + β.val * D.dlog x [MOD (D.q - 1)] := by
    simpa [add_mul] using hmod.mul_right (D.dlog x)
  have hq : D.q - 1 ≠ 0 := by have := D.one_lt_q; omega
  rw [exp_two_pi_I_div_eq_of_modEq hq hmod']
  congr 1
  push_cast
  ring

private lemma chi_norm (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) :
    ‖D.chi α x‖ = 1 := by
  simp only [FieldData.chi, if_neg hx]
  have heq : (2 * Real.pi * Complex.I * ((α.val * D.dlog x : ℕ) : ℂ) / ((D.q - 1 : ℕ) : ℂ)) =
      ((2 * Real.pi * ((α.val * D.dlog x : ℕ) : ℝ) / ((D.q - 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma chi_ne_zero (D : FieldData) (α : D.Lab) {x : D.Fq} (hx : x ≠ 0) :
    D.chi α x ≠ 0 := by
  simp [FieldData.chi, hx, Complex.exp_ne_zero]

private lemma chi_neg_lab (D : FieldData) (α : D.Lab) (x : D.Fq) :
    D.chi (-α) x = star (D.chi α x) := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  have h1 : D.chi (-α) x * D.chi α x = 1 := by
    rw [← chi_add_lab, neg_add_cancel, chi_zero_left D hx]
  have h2 : star (D.chi α x) * D.chi α x = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', chi_norm D α hx, Complex.ofReal_one, one_pow]
  exact mul_right_cancel₀ (chi_ne_zero D α hx) (h1.trans h2.symm)

private lemma chi_inv_right (D : FieldData) (α : D.Lab) (x : D.Fq) :
    D.chi α x⁻¹ = D.chi (-α) x := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero_right]
  have h1 : D.chi α x⁻¹ * D.chi α x = 1 := by
    rw [← chi_mul, inv_mul_cancel₀ hx, chi_one_right]
  have h2 : D.chi (-α) x * D.chi α x = 1 := by
    rw [← chi_add_lab, neg_add_cancel, chi_zero_left D hx]
  exact mul_right_cancel₀ (chi_ne_zero D α hx) (h1.trans h2.symm)

private lemma chi_div (D : FieldData) (α : D.Lab) (x y : D.Fq) :
    D.chi α (x / y) = D.chi α x * D.chi (-α) y := by
  rw [div_eq_mul_inv, chi_mul, chi_inv_right]

private lemma chi_neg_one_sq (D : FieldData) (α : D.Lab) :
    D.chi α (-1) ^ 2 = 1 := by
  rw [sq, ← chi_mul, neg_mul_neg, one_mul, chi_one_right]

private lemma star_chi_neg_one (D : FieldData) (α : D.Lab) :
    star (D.chi α (-1)) = D.chi α (-1) := by
  rw [← chi_neg_lab]
  have h1 : D.chi (-α) (-1) * D.chi α (-1) = 1 := by
    rw [← chi_add_lab, neg_add_cancel, chi_zero_left D (neg_ne_zero.mpr one_ne_zero)]
  have h2 : D.chi α (-1) * D.chi α (-1) = 1 := by
    rw [← sq, chi_neg_one_sq]
  exact mul_right_cancel₀ (chi_ne_zero D α (neg_ne_zero.mpr one_ne_zero)) (h1.trans h2.symm)

private lemma chi_gen_ne_one (D : FieldData) (hq : 2 < D.q) {α : D.Lab} (hα : α ≠ 0) :
    D.chi α D.gen ≠ 1 := by
  have hne := gen_ne_zero D
  simp only [FieldData.chi, if_neg hne, dlog_gen D hq, mul_one]
  intro heq
  rw [Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)] at heq
  have hlt : α.val < D.q - 1 := ZMod.val_lt α
  have hpos : 0 < α.val := by
    rcases Nat.eq_zero_or_pos α.val with h0 | hp
    · exact False.elim (hα ((ZMod.val_eq_zero α).mp h0))
    · exact hp
  exact (Nat.le_of_dvd hpos heq).not_gt hlt

private lemma sum_chi_fq_units (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0), D.chi α x =
      if α = 0 then (D.q : ℂ) - 1 else 0 := by
  split_ifs with hα
  · subst hα
    rw [Finset.sum_congr rfl (fun x hx => chi_zero_left D (Finset.mem_filter.mp hx).2),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun x : D.Fq => x ≠ 0)).card = D.q - 1 := by
      have hfilt : Finset.univ.filter (fun x : D.Fq => x ≠ 0) =
          Finset.univ \ ({0} : Finset D.Fq) := by ext x; simp
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_fq,
        Finset.card_singleton]
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  · set S := ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0), D.chi α x
    have hmul : D.chi α D.gen * S = S := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => D.gen * x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, mul_ne_zero (gen_ne_zero D) hx.2⟩
      · intro x₁ _ x₂ _ h
        exact mul_left_cancel₀ (gen_ne_zero D) h
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact ⟨D.gen⁻¹ * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mul_ne_zero (inv_ne_zero (gen_ne_zero D)) hy.2⟩,
          by rw [← mul_assoc, mul_inv_cancel₀ (gen_ne_zero D), one_mul]⟩
      · intro x _
        rw [chi_mul]
    have hne : D.chi α D.gen - 1 ≠ 0 := sub_ne_zero.mpr (chi_gen_ne_one D hq hα)
    have h0 : (D.chi α D.gen - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left hne

private lemma theta_zero_right (D : FieldData) (k : D.Lab2) : D.theta k 0 = 0 := by
  simp [FieldData.theta]

private lemma theta_one_right (D : FieldData) (k : D.Lab2) : D.theta k 1 = 1 := by
  simp [FieldData.theta, dlog2_one]

private lemma theta_zero_left (D : FieldData) {z : D.Fq2} (hz : z ≠ 0) : D.theta 0 z = 1 := by
  simp [FieldData.theta, hz]

private lemma theta_mul (D : FieldData) (k : D.Lab2) (z w : D.Fq2) :
    D.theta k (z * w) = D.theta k z * D.theta k w := by
  by_cases hz : z = 0
  · subst hz; simp [theta_zero_right]
  by_cases hw : w = 0
  · subst hw; simp [theta_zero_right]
  have hzw : z * w ≠ 0 := mul_ne_zero hz hw
  simp only [FieldData.theta, if_neg hz, if_neg hw, if_neg hzw, ← Complex.exp_add]
  have hmod : D.dlog2 (z * w) ≡ D.dlog2 z + D.dlog2 w [MOD (D.q ^ 2 - 1)] :=
    dlog2_modEq_of_pow D hzw (by rw [pow_add, h_pow_dlog2 D hz, h_pow_dlog2 D hw])
  have hmod' : k.val * D.dlog2 (z * w) ≡ k.val * D.dlog2 z + k.val * D.dlog2 w [MOD (D.q ^ 2 - 1)] := by
    simpa [mul_add] using hmod.mul_left k.val
  rw [exp_two_pi_I_div_eq_of_modEq (q_sq_sub_one_ne_zero D) hmod']
  congr 1
  push_cast
  ring

private lemma theta_add_lab (D : FieldData) (k₁ k₂ : D.Lab2) (z : D.Fq2) :
    D.theta (k₁ + k₂) z = D.theta k₁ z * D.theta k₂ z := by
  by_cases hz : z = 0
  · subst hz; simp [theta_zero_right]
  simp only [FieldData.theta, if_neg hz, ← Complex.exp_add]
  have hmod : (k₁ + k₂).val ≡ k₁.val + k₂.val [MOD (D.q ^ 2 - 1)] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _
  have hmod' : (k₁ + k₂).val * D.dlog2 z ≡
      k₁.val * D.dlog2 z + k₂.val * D.dlog2 z [MOD (D.q ^ 2 - 1)] := by
    simpa [add_mul] using hmod.mul_right (D.dlog2 z)
  rw [exp_two_pi_I_div_eq_of_modEq (q_sq_sub_one_ne_zero D) hmod']
  congr 1
  push_cast
  ring

private lemma q_sq_sub_one_eq_mul (D : FieldData) :
    D.q ^ 2 - 1 = (D.q + 1) * (D.q - 1) := by
  have hq := D.one_lt_q
  zify [hq.le, show 1 ≤ D.q ^ 2 by nlinarith]
  ring

private lemma theta_algebraMap (D : FieldData) (k : D.Lab2) (x : D.Fq) :
    D.theta k (algebraMap D.Fq D.Fq2 x) = D.chi (D.restrLab k) x := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, theta_zero_right, chi_zero_right]
  have hax : algebraMap D.Fq D.Fq2 x ≠ 0 := by
    simpa [map_eq_zero] using hx
  simp only [FieldData.theta, FieldData.chi, if_neg hax, if_neg hx]
  have hpow : D.h ^ ((D.q + 1) * D.dlog x) = algebraMap D.Fq D.Fq2 x := by
    rw [pow_mul, ← algebraMap_gen, ← map_pow, gen_pow_dlog D hx]
  have hmod1 : D.dlog2 (algebraMap D.Fq D.Fq2 x) ≡ (D.q + 1) * D.dlog x [MOD (D.q ^ 2 - 1)] :=
    dlog2_modEq_of_pow D hax hpow
  rw [exp_two_pi_I_div_eq_of_modEq (q_sq_sub_one_ne_zero D) (hmod1.mul_left k.val)]
  have hmod2 : (D.restrLab k).val ≡ k.val [MOD (D.q - 1)] := by
    simp only [FieldData.restrLab, ZMod.val_natCast]
    exact Nat.mod_modEq _ _
  have hq1 : D.q - 1 ≠ 0 := by have := D.one_lt_q; omega
  rw [exp_two_pi_I_div_eq_of_modEq hq1 (hmod2.mul_right (D.dlog x))]
  congr 1
  have hfac : ((D.q ^ 2 - 1 : ℕ) : ℂ) = ((D.q + 1 : ℕ) : ℂ) * ((D.q - 1 : ℕ) : ℂ) := by
    exact_mod_cast q_sq_sub_one_eq_mul D
  have hq1' : ((D.q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2' : ((D.q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq1
  rw [hfac]
  push_cast
  field_simp

private lemma theta_mul_q_add_one (D : FieldData) (δ : D.Lab) (z : D.Fq2) :
    D.theta (((D.q + 1) * δ.val : ℕ) : D.Lab2) z = D.chi δ (D.nrm z) := by
  by_cases hz : z = 0
  · subst hz; simp [FieldData.nrm, theta_zero_right, chi_zero_right]
  have hnz : D.nrm z ≠ 0 := by
    intro h0
    have h1 := algebraMap_nrm D z
    rw [h0, map_zero] at h1
    exact fq2_pow_ne_zero D hz (D.q + 1) h1.symm
  simp only [FieldData.theta, FieldData.chi, if_neg hz, if_neg hnz]
  have hpow : D.gen ^ D.dlog2 z = D.nrm z := by
    apply FaithfulSMul.algebraMap_injective D.Fq D.Fq2
    rw [map_pow, algebraMap_gen, algebraMap_nrm, ← pow_mul, mul_comm, pow_mul, h_pow_dlog2 D hz]
  have hmod1 : D.dlog (D.nrm z) ≡ D.dlog2 z [MOD (D.q - 1)] :=
    dlog_modEq_of_pow D hnz hpow
  have hq1 : D.q - 1 ≠ 0 := by have := D.one_lt_q; omega
  rw [exp_two_pi_I_div_eq_of_modEq hq1 (hmod1.mul_left δ.val)]
  have hmod2 : (((D.q + 1) * δ.val : ℕ) : D.Lab2).val ≡ (D.q + 1) * δ.val [MOD (D.q ^ 2 - 1)] := by
    rw [ZMod.val_natCast]
    exact Nat.mod_modEq _ _
  rw [exp_two_pi_I_div_eq_of_modEq (q_sq_sub_one_ne_zero D) (hmod2.mul_right (D.dlog2 z))]
  congr 1
  have hfac : ((D.q ^ 2 - 1 : ℕ) : ℂ) = ((D.q + 1 : ℕ) : ℂ) * ((D.q - 1 : ℕ) : ℂ) := by
    exact_mod_cast q_sq_sub_one_eq_mul D
  have hq1' : ((D.q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2' : ((D.q - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq1
  rw [hfac]
  push_cast
  field_simp

private lemma restrLab_add (D : FieldData) (k₁ k₂ : D.Lab2) :
    D.restrLab (k₁ + k₂) = D.restrLab k₁ + D.restrLab k₂ := by
  simp only [FieldData.restrLab]
  have hq : (D.q - 1) ∣ (D.q ^ 2 - 1) := ⟨D.q + 1, by rw [q_sq_sub_one_eq_mul, mul_comm]⟩
  have hmod := Nat.ModEq.of_dvd hq
    (by rw [ZMod.val_add]; exact Nat.mod_modEq _ _ : (k₁ + k₂).val ≡ k₁.val + k₂.val [MOD (D.q ^ 2 - 1)])
  rw [← ZMod.natCast_eq_natCast_iff] at hmod
  simpa [Nat.cast_add] using hmod

private lemma restrLab_q_add_one_mul (D : FieldData) (δ : D.Lab) :
    D.restrLab (((D.q + 1) * δ.val : ℕ) : D.Lab2) = 2 * δ := by
  simp only [FieldData.restrLab]
  have hq : (D.q - 1) ∣ (D.q ^ 2 - 1) := ⟨D.q + 1, by rw [q_sq_sub_one_eq_mul, mul_comm]⟩
  have hmod1 : (((D.q + 1) * δ.val : ℕ) : D.Lab2).val ≡ (D.q + 1) * δ.val [MOD (D.q ^ 2 - 1)] := by
    rw [ZMod.val_natCast]; exact Nat.mod_modEq _ _
  have hmod2 := Nat.ModEq.of_dvd hq hmod1
  have hqmod : D.q + 1 ≡ 2 [MOD (D.q - 1)] := by
    rw [Nat.modEq_iff_dvd]
    exact ⟨-1, by have := D.one_lt_q; omega⟩
  have hmod3 := hmod2.trans (hqmod.mul_right δ.val)
  rw [← ZMod.natCast_eq_natCast_iff] at hmod3
  simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hmod3

private lemma theta_h_ne_one (D : FieldData) (_hq : 2 < D.q) {k : D.Lab2} (hk : k ≠ 0) :
    D.theta k D.h ≠ 1 := by
  have hne := h_ne_zero D
  simp only [FieldData.theta, if_neg hne, dlog2_h, mul_one]
  intro heq
  rw [Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (q_sq_sub_one_ne_zero D)] at heq
  have hlt : k.val < D.q ^ 2 - 1 := ZMod.val_lt k
  have hpos : 0 < k.val := by
    rcases Nat.eq_zero_or_pos k.val with h0 | hp
    · exact False.elim (hk ((ZMod.val_eq_zero k).mp h0))
    · exact hp
  exact (Nat.le_of_dvd hpos heq).not_gt hlt

private lemma sum_theta_fq2_units (D : FieldData) (hq : 2 < D.q) (k : D.Lab2) :
    ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0), D.theta k z =
      if k = 0 then (D.q : ℂ) ^ 2 - 1 else 0 := by
  split_ifs with hk
  · subst hk
    rw [Finset.sum_congr rfl (fun z hz => theta_zero_left D (Finset.mem_filter.mp hz).2),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun z : D.Fq2 => z ≠ 0)).card = D.q ^ 2 - 1 := by
      have hfilt : Finset.univ.filter (fun z : D.Fq2 => z ≠ 0) =
          Finset.univ \ ({0} : Finset D.Fq2) := by ext z; simp
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_fq2,
        Finset.card_singleton]
    rw [hcard, Nat.cast_sub (by have := D.one_lt_q; nlinarith), Nat.cast_pow, Nat.cast_one]
  · set S := ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0), D.theta k z
    have hmul : D.theta k D.h * S = S := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun z _ => D.h * z) ?_ ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ _, mul_ne_zero (h_ne_zero D) hz.2⟩
      · intro z₁ _ z₂ _ h
        exact mul_left_cancel₀ (h_ne_zero D) h
      · intro w hw
        rw [Finset.mem_filter] at hw
        exact ⟨D.h⁻¹ * w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mul_ne_zero (inv_ne_zero (h_ne_zero D)) hw.2⟩,
          by rw [← mul_assoc, mul_inv_cancel₀ (h_ne_zero D), one_mul]⟩
      · intro z _
        rw [theta_mul]
    have hne : D.theta k D.h - 1 ≠ 0 := sub_ne_zero.mpr (theta_h_ne_one D hq hk)
    have h0 : (D.theta k D.h - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left hne

private lemma psi_zero (D : FieldData) : D.psi 0 = 1 := by
  simp [FieldData.psi]

private lemma psi_add (D : FieldData) (x y : D.Fq) :
    D.psi (x + y) = D.psi x * D.psi y := by
  simp only [FieldData.psi, map_add, ← Complex.exp_add]
  have hmod : (Algebra.trace (ZMod D.p) D.Fq x + Algebra.trace (ZMod D.p) D.Fq y).val ≡
      (Algebra.trace (ZMod D.p) D.Fq x).val + (Algebra.trace (ZMod D.p) D.Fq y).val [MOD D.p] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _
  rw [exp_two_pi_I_div_eq_of_modEq D.hp.ne_zero hmod]
  congr 1
  push_cast
  ring

private lemma psi_nontrivial (D : FieldData) : ∃ c : D.Fq, D.psi c ≠ 1 := by
  have := fq_isDomain D
  let P : Polynomial D.Fq := ∑ i ∈ Finset.range D.r, Polynomial.X ^ (D.p ^ i)
  have hrm1 : D.r - 1 ∈ Finset.range D.r := Finset.mem_range.mpr (by have := D.hr; omega)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial D.Fq => q.coeff (D.p ^ (D.r - 1))) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single (D.r - 1)] at hc
    · simp at hc
    · intro i hi hne
      rw [Finset.mem_range] at hi
      have hne_pow : D.p ^ (D.r - 1) ≠ D.p ^ i :=
        fun h => hne (Nat.pow_right_injective D.hp.one_lt h).symm
      simp [hne_pow]
    · intro habs; exact False.elim (habs hrm1)
  have hdeg : P.natDegree < D.q := by
    have hle : P.natDegree ≤ D.p ^ (D.r - 1) := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Polynomial.natDegree_X_pow]
      exact Nat.pow_le_pow_right D.hp.pos (by omega)
    have hlt : D.p ^ (D.r - 1) < D.p ^ D.r :=
      Nat.pow_lt_pow_right D.hp.one_lt (by have := D.hr; omega)
    exact lt_of_le_of_lt hle hlt
  have hcard : P.roots.toFinset.card < Fintype.card D.Fq := by
    calc P.roots.toFinset.card
        ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ < D.q := hdeg
      _ = Fintype.card D.Fq := (card_fq D).symm
  obtain ⟨c, hc_mem⟩ : ∃ c : D.Fq, c ∉ P.roots.toFinset := by
    by_contra h
    push Not at h
    have hsub : Finset.univ ⊆ P.roots.toFinset := fun x _ => h x
    exact (Finset.card_le_card hsub).not_gt hcard
  have htr_ne : Algebra.trace (ZMod D.p) D.Fq c ≠ 0 := by
    intro h0
    have hmap := FiniteField.algebraMap_trace_eq_sum_pow (ZMod D.p) D.Fq c
    rw [finrank_fq, Nat.card_zmod, h0, map_zero] at hmap
    have heval : P.eval c = 0 := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_X_pow]
      exact hmap.symm
    exact hc_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr heval))
  refine ⟨c, ?_⟩
  simp only [FieldData.psi]
  intro heq
  rw [Complex.exp_two_pi_mul_I_mul_div_eq_one_iff D.hp.ne_zero] at heq
  have : NeZero D.p := ⟨D.hp.ne_zero⟩
  have hval_lt : (Algebra.trace (ZMod D.p) D.Fq c).val < D.p := ZMod.val_lt _
  have hval_pos : 0 < (Algebra.trace (ZMod D.p) D.Fq c).val := by
    rcases Nat.eq_zero_or_pos (Algebra.trace (ZMod D.p) D.Fq c).val with h0 | hp
    · exact False.elim (htr_ne ((ZMod.val_eq_zero _).mp h0))
    · exact hp
  exact (Nat.le_of_dvd hval_pos heq).not_gt hval_lt

private lemma sum_psi_mul (D : FieldData) (b : D.Fq) :
    ∑ x : D.Fq, D.psi (b * x) = if b = 0 then (D.q : ℂ) else 0 := by
  split_ifs with hb
  · subst hb
    simp [psi_zero, Finset.sum_const, Finset.card_univ, card_fq]
  · have hbij : ∑ x : D.Fq, D.psi (b * x) = ∑ y : D.Fq, D.psi y :=
      Finset.sum_bij (fun x _ => b * x) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel₀ hb h)
        (fun y _ => ⟨b⁻¹ * y, Finset.mem_univ _, by rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]⟩)
        (fun _ _ => rfl)
    rw [hbij]
    obtain ⟨c, hc⟩ := psi_nontrivial D
    set S := ∑ y : D.Fq, D.psi y
    have hshift : D.psi c * S = S := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun y _ => c + y) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => add_left_cancel h)
        (fun z _ => ⟨z - c, Finset.mem_univ _, add_sub_cancel c z⟩)
        (fun y _ => by rw [psi_add])
    have h0 : (D.psi c - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc)

private lemma gauss_zero (D : FieldData) : D.gauss 0 = -1 := by
  simp only [FieldData.gauss, FieldData.gaussG, one_mul]
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [chi_zero_left D (Finset.mem_filter.mp hx).2, one_mul])]
  have hsum : ∑ x : D.Fq, D.psi x = 0 := by
    simpa using sum_psi_mul D 1
  have hsplit : ∑ x : D.Fq, D.psi x =
      D.psi 0 + ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0), D.psi x := by
    rw [← Finset.add_sum_erase Finset.univ D.psi (Finset.mem_univ 0)]
    congr 1
    apply Finset.sum_congr
    · ext x; simp [Finset.mem_erase]
    · intro _ _; rfl
  rw [hsplit, psi_zero] at hsum
  linear_combination hsum

private lemma jacobi_neg (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    D.jacobi α (-α) = if α = 0 then (D.q : ℂ) - 2 else -D.chi α (-1) := by
  simp only [FieldData.jacobi]
  split_ifs with hα
  · subst hα
    rw [Finset.sum_congr rfl (fun x hx => by
      have hx' := (Finset.mem_filter.mp hx).2
      rw [chi_zero_left D hx'.1, neg_zero, chi_zero_left D (sub_ne_zero.mpr hx'.2.symm), mul_one])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : Finset.univ.filter (fun x : D.Fq => x ≠ 0 ∧ x ≠ 1) =
        Finset.univ \ ({0, 1} : Finset D.Fq) := by
      ext x; simp
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_fq,
      Finset.card_pair (zero_ne_one : (0 : D.Fq) ≠ 1), Nat.cast_sub (by omega), Nat.cast_ofNat]
  · have hsum : ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0 ∧ x ≠ 1),
        D.chi α x * D.chi (-α) (1 - x) =
        ∑ u ∈ Finset.univ.filter (fun u : D.Fq => u ≠ 0 ∧ u ≠ -1), D.chi α u := by
      refine Finset.sum_bij (fun x _ => x / (1 - x)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.2.symm
        refine ⟨Finset.mem_univ _, div_ne_zero hx.2.1 h1x, ?_⟩
        intro heq
        rw [div_eq_iff h1x] at heq
        have : (1 : D.Fq) = 0 := by linear_combination heq
        exact one_ne_zero this
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_filter] at hx₁ hx₂
        have h1 : 1 - x₁ ≠ 0 := sub_ne_zero.mpr hx₁.2.2.symm
        have h2 : 1 - x₂ ≠ 0 := sub_ne_zero.mpr hx₂.2.2.symm
        rw [field_div_eq_div_iff h1 h2] at heq
        linear_combination heq
      · intro u hu
        rw [Finset.mem_filter] at hu
        have h1u : 1 + u ≠ 0 := fun h => hu.2.2 (by linear_combination h)
        refine ⟨u / (1 + u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, div_ne_zero hu.2.1 h1u, ?_⟩, ?_⟩
        · intro heq
          rw [field_div_eq_one_iff_eq h1u] at heq
          exact one_ne_zero (by linear_combination -heq : (1 : D.Fq) = 0)
        · have hsub : 1 - u / (1 + u) = 1 / (1 + u) := by
            calc 1 - u / (1 + u) = (1 + u) / (1 + u) - u / (1 + u) := by rw [div_self h1u]
              _ = (1 + u - u) / (1 + u) := (sub_div _ _ _).symm
              _ = 1 / (1 + u) := by rw [add_sub_cancel_right]
          rw [hsub, div_div_div_cancel_right₀ h1u, div_one]
      · intro x _
        rw [chi_div]
    rw [hsum]
    have hsplit : ∑ u ∈ Finset.univ.filter (fun u : D.Fq => u ≠ 0), D.chi α u =
        D.chi α (-1) + ∑ u ∈ Finset.univ.filter (fun u : D.Fq => u ≠ 0 ∧ u ≠ -1), D.chi α u := by
      have hm1 : (-1 : D.Fq) ∈ Finset.univ.filter (fun u : D.Fq => u ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr one_ne_zero⟩
      rw [← Finset.add_sum_erase _ _ hm1]
      congr 1
      apply Finset.sum_congr
      · ext u; simp [Finset.mem_erase, and_comm]
      · intro _ _; rfl
    rw [sum_chi_fq_units D hq α, if_neg hα] at hsplit
    linear_combination -hsplit

private lemma gauss_mul_gauss_split (D : FieldData) (α β : D.Lab) :
    D.gauss α * D.gauss β =
      D.chi β (-1) * ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0), D.chi (α + β) x +
      D.jacobi α β * D.gauss (α + β) := by
  simp only [FieldData.gauss, FieldData.gaussG, one_mul, FieldData.jacobi]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let S0 := Finset.univ.filter (fun p : D.Fq × D.Fq => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 = 0)
  let S1 := Finset.univ.filter (fun p : D.Fq × D.Fq => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0)
  have hprod : ∑ x ∈ Finset.univ.filter (fun x : D.Fq => x ≠ 0),
      ∑ y ∈ Finset.univ.filter (fun y : D.Fq => y ≠ 0),
        D.chi α x * D.psi x * (D.chi β y * D.psi y) =
      (∑ p ∈ S0, D.chi α p.1 * D.chi β p.2 * D.psi (p.1 + p.2)) +
      (∑ p ∈ S1, D.chi α p.1 * D.chi β p.2 * D.psi (p.1 + p.2)) := by
    rw [← Finset.sum_product']
    have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2.2 h1.2.2)
    have hunion : S0 ∪ S1 = Finset.univ.filter (fun x : D.Fq => x ≠ 0) ×ˢ
        Finset.univ.filter (fun y : D.Fq => y ≠ 0) := by
      ext ⟨x, y⟩
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      tauto
    rw [← hunion, Finset.sum_union hdisj]
    have hterm : ∀ p : D.Fq × D.Fq,
        D.chi α p.1 * D.psi p.1 * (D.chi β p.2 * D.psi p.2) =
          D.chi α p.1 * D.chi β p.2 * D.psi (p.1 + p.2) := by
      intro p; rw [psi_add]; ring
    simp_rw [hterm]
  rw [hprod]
  congr 1
  · refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2.2.2
      have h2 := (Finset.mem_filter.mp hp₂).2.2.2
      ext
      · exact heq
      · linear_combination h1 - h2 - heq
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨(x, -x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2, neg_ne_zero.mpr hx.2,
        add_neg_cancel x⟩, rfl⟩
    · intro p hp
      have hadd : p.1 + p.2 = 0 := (Finset.mem_filter.mp hp).2.2.2
      have hp2 : p.2 = (-1) * p.1 := by linear_combination hadd
      rw [hadd, psi_zero, mul_one, hp2, chi_mul, chi_add_lab]
      ring
  · simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => (p.1 + p.2, p.1 / (p.1 + p.2))) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, hp.2.2.2⟩, Finset.mem_univ _, div_ne_zero hp.2.1 hp.2.2.2, ?_⟩
      intro hdiv
      rw [field_div_eq_one_iff_eq hp.2.2.2] at hdiv
      exact hp.2.2.1 (by linear_combination -hdiv)
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have hs : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Prod.fst heq
      have hd : p₁.1 / (p₁.1 + p₁.2) = p₂.1 / (p₂.1 + p₂.2) := congrArg Prod.snd heq
      rw [hs, div_left_inj' hp₂.2.2.2] at hd
      ext
      · exact hd
      · linear_combination hs - hd
    · intro q hq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
      refine ⟨(q.1 * q.2, q.1 * (1 - q.2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mul_ne_zero hq.1.2 hq.2.2.1, mul_ne_zero hq.1.2 (sub_ne_zero.mpr hq.2.2.2.symm),
        by rw [show q.1 * q.2 + q.1 * (1 - q.2) = q.1 by ring]; exact hq.1.2⟩, ?_⟩
      ext
      · ring
      · have hsum : q.1 * q.2 + q.1 * (1 - q.2) = q.1 := by ring
        rw [hsum, mul_div_cancel_left₀ _ hq.1.2]
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hz : p.1 + p.2 ≠ 0 := hp.2.2.2
      have hp1 : p.1 = (p.1 + p.2) * (p.1 / (p.1 + p.2)) := (mul_div_cancel₀ _ hz).symm
      have hp2 : p.2 = (p.1 + p.2) * (1 - p.1 / (p.1 + p.2)) := by
        rw [mul_sub, mul_one, ← hp1]; ring
      calc D.chi α p.1 * D.chi β p.2 * D.psi (p.1 + p.2)
          = D.chi α ((p.1 + p.2) * (p.1 / (p.1 + p.2))) *
              D.chi β ((p.1 + p.2) * (1 - p.1 / (p.1 + p.2))) * D.psi (p.1 + p.2) := by
                conv_lhs =>
                  arg 1
                  arg 1
                  rw [hp1]
                conv_lhs =>
                  arg 1
                  arg 2
                  rw [hp2]
        _ = D.chi α (p.1 / (p.1 + p.2)) * D.chi β (1 - p.1 / (p.1 + p.2)) *
              (D.chi (α + β) (p.1 + p.2) * D.psi (p.1 + p.2)) := by
                rw [chi_mul, chi_mul, chi_add_lab]; ring

private lemma gauss_mul_gauss_neg (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    D.gauss α * D.gauss (-α) = if α = 0 then 1 else D.chi α (-1) * (D.q : ℂ) := by
  split_ifs with hα
  · subst hα; rw [neg_zero, gauss_zero]; ring
  · rw [gauss_mul_gauss_split, add_neg_cancel, sum_chi_fq_units D hq 0, if_pos rfl,
      jacobi_neg D hq α, if_neg hα, gauss_zero]
    have hneg : D.chi (-α) (-1) = D.chi α (-1) := by
      rw [chi_neg_lab, star_chi_neg_one]
    rw [hneg]
    ring

private lemma tr_eq_zero_iff (D : FieldData) {ζ : D.Fq2} (hζ0 : ζ ≠ 0) (hζtr : D.tr ζ = 0)
    (z : D.Fq2) : z ≠ 0 ∧ D.tr z = 0 ↔ ∃ t : D.Fq, t ≠ 0 ∧ z = algebraMap D.Fq D.Fq2 t * ζ := by
  constructor
  · rintro ⟨hz0, hztr⟩
    have hζq : ζ ^ D.q = -ζ := by
      have h := algebraMap_tr D ζ
      rw [hζtr, map_zero] at h
      linear_combination -h
    have hzq : z ^ D.q = -z := by
      have h := algebraMap_tr D z
      rw [hztr, map_zero] at h
      linear_combination -h
    have hpow : (z / ζ) ^ D.q = z / ζ := by
      rw [fq2_div_pow_q, hzq, hζq, field_neg_div_neg]
    obtain ⟨t, ht⟩ := (fq2_pow_q_eq_self_iff D (z / ζ)).mp hpow
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, map_zero] at ht; exact div_ne_zero hz0 hζ0 ht.symm
    exact ⟨t, ht0, by rw [ht, div_mul_cancel₀ _ hζ0]⟩
  · rintro ⟨t, ht0, rfl⟩
    refine ⟨mul_ne_zero (by simpa [map_eq_zero] using ht0) hζ0, ?_⟩
    have hsmul : algebraMap D.Fq D.Fq2 t * ζ = t • ζ := (Algebra.smul_def t ζ).symm
    rw [FieldData.tr, hsmul, map_smul, show Algebra.trace D.Fq D.Fq2 ζ = D.tr ζ from rfl,
      hζtr, smul_zero]

private def Z_all (D : FieldData) : Finset D.Fq2 :=
  Finset.univ.filter (fun z : D.Fq2 => D.tr z = 1)

private lemma lab2_fixed_iff_dvd (D : FieldData) (hq : 2 < D.q) (k : D.Lab2) :
    (D.q : D.Lab2) * k = k ↔ D.q + 1 ∣ k.val := by
  have hq1 : 1 ≤ D.q := by omega
  have hsub : ((D.q - 1 : ℕ) : D.Lab2) * k = (D.q : D.Lab2) * k - k := by
    rw [Nat.cast_sub hq1, Nat.cast_one, sub_mul, one_mul]
  constructor
  · intro heq
    have h0 : ((D.q - 1 : ℕ) : D.Lab2) * k = 0 := by rw [hsub, heq, sub_self]
    rw [← ZMod.natCast_zmod_val k, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    conv_lhs at h0 => rw [q_sq_sub_one_eq_mul, mul_comm]
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < D.q - 1)).mp h0
  · rintro ⟨m, hm⟩
    rw [← sub_eq_zero, ← hsub, ← ZMod.natCast_zmod_val k, hm, ← Nat.cast_mul,
      show (D.q - 1) * ((D.q + 1) * m) = (D.q ^ 2 - 1) * m by rw [q_sq_sub_one_eq_mul]; ring,
      ZMod.natCast_eq_zero_iff]
    exact ⟨m, rfl⟩

private def S1 (D : FieldData) (θ : D.Lab2) (α : D.Lab) : ℂ :=
  ∑ z ∈ Z_all D, D.theta θ z * D.chi (-α) (D.nrm z)

private lemma cusp_shift_ne_zero (D : FieldData) (hq : 2 < D.q)
    (k : {k : D.Lab2 // D.IsCuspLabel k}) (α : D.Lab) :
    k.1 + (((D.q + 1) * (-α).val : ℕ) : D.Lab2) ≠ 0 := by
  intro h0
  set c : D.Lab2 := (((D.q + 1) * (-α).val : ℕ) : D.Lab2)
  have hc : (D.q : D.Lab2) * c = c := by
    rw [← sub_eq_zero]
    have hq1 : 1 ≤ D.q := by omega
    calc (D.q : D.Lab2) * c - c
        = ((D.q - 1 : ℕ) : D.Lab2) * c := by rw [Nat.cast_sub hq1, Nat.cast_one, sub_mul, one_mul]
      _ = (((D.q ^ 2 - 1) * (-α).val : ℕ) : D.Lab2) := by
            simp only [c, ← Nat.cast_mul]; congr 1
            rw [← mul_assoc, mul_comm (D.q - 1) (D.q + 1), ← q_sq_sub_one_eq_mul]
      _ = (((D.q ^ 2 - 1 : ℕ) : D.Lab2) * ((-α).val : D.Lab2)) := by rw [Nat.cast_mul]
      _ = 0 := by rw [ZMod.natCast_self, zero_mul]
  have hk : k.1 = -c := eq_neg_of_add_eq_zero_left h0
  have hfix : (D.q : D.Lab2) * k.1 = k.1 := by rw [hk, mul_neg, hc]
  exact k.2.1 ((lab2_fixed_iff_dvd D hq k.1).mp hfix)

private lemma gaussQ2_shifted (D : FieldData) (k : D.Lab2) (α : D.Lab) :
    D.gaussQ2 (fun z => D.theta k z * D.chi (-α) (D.nrm z)) =
      D.gaussQ2 (D.theta (k + (((D.q + 1) * (-α).val : ℕ) : D.Lab2))) := by
  simp only [FieldData.gaussQ2]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [theta_add_lab, theta_mul_q_add_one]

lemma traceGauss (D : FieldData) (hq : 2 < D.q) {k : D.Lab2} (hk : k ≠ 0)
    (hr : D.restrLab k = 0) {ζ : D.Fq2} (hζ0 : ζ ≠ 0) (hζtr : D.tr ζ = 0) :
    D.gaussQ2 (D.theta k) = (D.q : ℂ)*D.theta k ζ := by
  set β := D.restrLab k
  set S : D.Fq → ℂ := fun t =>
    ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0 ∧ D.tr z = t), D.theta k z
  have hSt : ∀ t : D.Fq, t ≠ 0 → S t = D.chi β t * S 1 := by
    intro t ht
    simp only [S, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun z _ => algebraMap D.Fq D.Fq2 t * z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      have htr : D.tr (algebraMap D.Fq D.Fq2 t * z) = t := by
        have hmul : algebraMap D.Fq D.Fq2 t * z = t • z := (Algebra.smul_def t z).symm
        rw [FieldData.tr, hmul, map_smul, show Algebra.trace D.Fq D.Fq2 z = D.tr z from rfl,
          hz.2.2, smul_eq_mul, mul_one]
      exact ⟨Finset.mem_univ _, mul_ne_zero (by simpa [map_eq_zero] using ht) hz.2.1, htr⟩
    · intro z₁ _ z₂ _ heq
      exact mul_left_cancel₀ (by simpa [map_eq_zero] using ht) heq
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨algebraMap D.Fq D.Fq2 t⁻¹ * w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mul_ne_zero (by simpa [map_eq_zero] using inv_ne_zero ht) hw.2.1, ?_⟩, ?_⟩
      · have hmul : algebraMap D.Fq D.Fq2 t⁻¹ * w = t⁻¹ • w := (Algebra.smul_def t⁻¹ w).symm
        rw [FieldData.tr, hmul, map_smul, show Algebra.trace D.Fq D.Fq2 w = D.tr w from rfl,
          hw.2.2, smul_eq_mul, inv_mul_cancel₀ ht]
      · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
    · intro z _
      rw [theta_mul, theta_algebraMap]
  have hS0 : S 0 = if β = 0 then ((D.q : ℂ) - 1) * D.theta k ζ else 0 := by
    have hbij : S 0 = ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0),
        D.theta k (algebraMap D.Fq D.Fq2 t * ζ) := by
      simp only [S]
      symm
      refine Finset.sum_bij (fun t _ => algebraMap D.Fq D.Fq2 t * ζ) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        obtain ⟨hz0, htr⟩ := (tr_eq_zero_iff D hζ0 hζtr (algebraMap D.Fq D.Fq2 t * ζ)).mpr
          ⟨t, ht.2, rfl⟩
        exact ⟨Finset.mem_univ _, hz0, htr⟩
      · intro t₁ _ t₂ _ heq
        exact FaithfulSMul.algebraMap_injective D.Fq D.Fq2 (mul_right_cancel₀ hζ0 heq)
      · intro z hz
        rw [Finset.mem_filter] at hz
        obtain ⟨t, ht0, rfl⟩ := (tr_eq_zero_iff D hζ0 hζtr z).mp hz.2
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hterm : ∀ t : D.Fq, D.theta k (algebraMap D.Fq D.Fq2 t * ζ) = D.theta k ζ * D.chi β t := by
      intro t; rw [theta_mul, theta_algebraMap, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum, sum_chi_fq_units D hq β]
    split_ifs <;> ring
  have hg : D.gaussQ2 (D.theta k) = S 0 + D.gauss β * S 1 := by
    simp only [FieldData.gaussQ2, FieldData.gauss, FieldData.gaussG, one_mul]
    have hpart : ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0), D.theta k z * D.psi (D.tr z) =
        ∑ t : D.Fq, ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0 ∧ D.tr z = t),
          D.theta k z * D.psi (D.tr z) := by
      rw [← Finset.sum_fiberwise (Finset.univ.filter (fun z : D.Fq2 => z ≠ 0)) D.tr]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr
      · ext z; simp [and_comm]
      · intro _ _; rfl
    rw [hpart]
    have hsplit : ∑ t : D.Fq, ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0 ∧ D.tr z = t),
          D.theta k z * D.psi (D.tr z) =
        (∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0 ∧ D.tr z = 0),
          D.theta k z * D.psi (D.tr z)) +
        ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0),
          ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0 ∧ D.tr z = t),
            D.theta k z * D.psi (D.tr z) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : D.Fq))]
      congr 1
      apply Finset.sum_congr
      · ext t; simp [Finset.mem_erase]
      · intro _ _; rfl
    rw [hsplit]
    have h0' : ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0 ∧ D.tr z = 0),
        D.theta k z * D.psi (D.tr z) = S 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [(Finset.mem_filter.mp hz).2.2, psi_zero, mul_one]
    have ht' : ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0),
          ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0 ∧ D.tr z = t),
            D.theta k z * D.psi (D.tr z) =
        ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0), S t * D.psi t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2.2]),
        ← Finset.sum_mul]
    rw [h0', ht']
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hSt t (Finset.mem_filter.mp ht).2]
    ring
  rw [hg, hS0]
  have hβ : β = 0 := hr
  rw [if_pos hβ]
  have htot : ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0), D.theta k z = 0 := by
    rw [sum_theta_fq2_units D hq k, if_neg hk]
  have hpart : ∑ z ∈ Finset.univ.filter (fun z : D.Fq2 => z ≠ 0), D.theta k z =
      S 0 + ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0), S t := by
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun z : D.Fq2 => z ≠ 0)) D.tr]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : D.Fq))]
    congr 1
    · apply Finset.sum_congr
      · ext z; simp [and_comm]
      · intro _ _; rfl
    · apply Finset.sum_congr
      · ext t; simp [Finset.mem_erase]
      · intro t _
        apply Finset.sum_congr
        · ext z; simp [and_comm]
        · intro _ _; rfl
  rw [hpart, hS0, if_pos hβ] at htot
  have hsum_t : ∑ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0), S t =
      ((D.q : ℂ) - 1) * S 1 := by
    have ht_eq : ∀ t ∈ Finset.univ.filter (fun t : D.Fq => t ≠ 0), S t = S 1 := by
      intro t ht
      rw [hSt t (Finset.mem_filter.mp ht).2, hβ, chi_zero_left D (Finset.mem_filter.mp ht).2,
        one_mul]
    rw [Finset.sum_congr rfl ht_eq, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun t : D.Fq => t ≠ 0)).card = D.q - 1 := by
      have hfilt : Finset.univ.filter (fun t : D.Fq => t ≠ 0) =
          Finset.univ \ ({0} : Finset D.Fq) := by ext t; simp
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_fq,
        Finset.card_singleton]
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsum_t] at htot
  have hq1 : ((D.q : ℂ) - 1) ≠ 0 := by
    have hqr : (2 : ℝ) < D.q := by exact_mod_cast hq
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hrel : ((D.q : ℂ) - 1) * (D.theta k ζ + S 1) = 0 := by linear_combination htot
  have hzeta : D.theta k ζ = -S 1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hrel).resolve_left hq1)
  rw [hβ,gauss_zero]
  linear_combination -(by linear_combination hzeta : D.theta k ζ + S 1 = 0)


lemma neg_of_half_order {K : Type} [Field K] (g : K) (e : ℕ) (he : 0<e)
    (ho : orderOf g=e+e) : g^e=-1 := by
  have hsq : (g^e)^2=1 := by
    rw [pow_two,← pow_add,← ho,pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hsq with h | h
  · have hle := Nat.le_of_dvd he (orderOf_dvd_of_pow_eq_one h)
    omega
  · exact h

lemma neg_one_even_q (D : FieldData) (he : D.q%2=0) : (-1 : D.Fq)=1 := by
  have hn : (-1:D.Fq)^(D.q-1)=1 := by
    obtain ⟨e,h⟩ := exists_gen_pow D (neg_ne_zero.mpr one_ne_zero)
    rw [← h,← pow_mul,Nat.mul_comm,pow_mul,← orderOf_gen,pow_orderOf_eq_one,one_pow]
  have hq := D.one_lt_q
  have he' : Odd (D.q-1) := ⟨(D.q-1)/2,by omega⟩
  simpa [he'.neg_one_pow] using hn

lemma chi_pow (D : FieldData) (α : D.Lab) (g : D.Fq) (n : ℕ) :
    D.chi α (g^n) = (D.chi α g)^n := by
  induction n with
  | zero => simp [chi_one_right]
  | succ n ih => rw [pow_succ,chi_mul,ih,pow_succ]

lemma theta_pow (D : FieldData) (k : D.Lab2) (g : D.Fq2) (n : ℕ) :
    D.theta k (g^n) = (D.theta k g)^n := by
  induction n with
  | zero => simp [theta_one_right]
  | succ n ih => rw [pow_succ,theta_mul,ih,pow_succ]

lemma chi_sign (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    D.chi α (-1) = if D.q%2=0 then 1 else (-1:ℂ)^α.val := by
  by_cases he : D.q%2=0
  · simp only [he,if_true,neg_one_even_q D he,chi_one_right]
  · rw [if_neg he]
    let e := (D.q-1)/2
    have he0 : 0<e := by dsimp [e]; omega
    have hoe : D.q-1=e+e := by dsimp [e]; omega
    have hneg := neg_of_half_order D.gen e he0 ((orderOf_gen D).trans hoe)
    rw [← hneg,chi_pow,FieldData.chi,if_neg (gen_ne_zero D),dlog_gen D hq,
      Nat.mul_one,← Complex.exp_nat_mul]
    have hc : ((D.q-1 : ℕ):ℂ) = (e:ℂ)+(e:ℂ) := by exact_mod_cast hoe
    have henz : (e:ℂ) ≠ 0 := by exact_mod_cast he0.ne'
    have ex : (e:ℂ) * (2 * Real.pi * Complex.I * (α.val:ℂ) / ((D.q-1:ℕ):ℂ)) =
        (α.val:ℂ) * (Real.pi * Complex.I) := by rw [hc]; field_simp; ring
    rw [ex,Complex.exp_nat_mul,Complex.exp_pi_mul_I]

lemma theta_trace_phase (D : FieldData) (hq : 2 < D.q) {k : D.Lab2} (hk : k≠0)
    (hr : D.restrLab k=0) :
    D.gaussQ2 (D.theta k) = (D.q:ℂ)*(if D.q%2=0 then 1 else (-1:ℂ)^(k.val/(D.q-1))) := by
  by_cases he : D.q%2=0
  · rw [if_pos he]
    have h1 := congrArg (algebraMap D.Fq D.Fq2) (neg_one_even_q D he)
    have hneg : (-1:D.Fq2)=1 := by simpa using h1
    have ht : D.tr 1=0 := by
      apply FaithfulSMul.algebraMap_injective D.Fq D.Fq2
      rw [algebraMap_tr,map_zero,one_pow]; calc (1:D.Fq2)+1 = 1+(-1) := congrArg (fun z : D.Fq2 => 1+z) hneg.symm
                                          _ = 0 := by simp
    simpa [theta_one_right] using traceGauss D hq hk hr one_ne_zero ht
  · rw [if_neg he]
    let e := (D.q+1)/2
    have he0 : 0<e := by dsimp [e]; omega
    have hqq : D.q+1=e+e := by dsimp [e]; omega
    have hm : D.q-1+1=D.q := by omega
    have hprod : (D.q-1)*(D.q+1) = D.q^2-1 := by rw [q_sq_sub_one_eq_mul]; ring
    have ho : orderOf D.h = e*(D.q-1)+e*(D.q-1) := by
      rw [show orderOf D.h=D.q^2-1 from D.h_order,← hprod,hqq]; ring
    have hhalf := neg_of_half_order D.h (e*(D.q-1)) (Nat.mul_pos he0 (by omega)) ho
    let ζ := D.h^e
    have hζ0 : ζ ≠ 0 := fq2_pow_ne_zero D (h_ne_zero D) _
    have hζtr : D.tr ζ=0 := by
      apply FaithfulSMul.algebraMap_injective D.Fq D.Fq2
      rw [algebraMap_tr,map_zero,← hm,pow_succ]
      change D.h^e + (D.h^e)^(D.q-1)*D.h^e = 0
      rw [← pow_mul,hhalf]; ring
    rw [traceGauss D hq hk hr hζ0 hζtr]
    congr 1
    have hdvd : D.q-1 ∣ k.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      exact hr
    have hquot := Nat.div_mul_cancel hdvd
    have hquo : (k.val:ℂ) = ((k.val/(D.q-1):ℕ):ℂ)*((D.q-1:ℕ):ℂ) := by exact_mod_cast hquot.symm
    have hden : ((D.q^2-1:ℕ):ℂ) = ((D.q-1:ℕ):ℂ)*((e:ℂ)+(e:ℂ)) := by
      exact_mod_cast (hprod.symm.trans (congrArg (fun n : ℕ => (D.q-1)*n) hqq))
    have hm0 : ((D.q-1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : D.q-1 ≠ 0)
    have hec : (e:ℂ) ≠ 0 := by exact_mod_cast he0.ne'
    change D.theta k (D.h^e) = _
    rw [theta_pow,FieldData.theta,if_neg (h_ne_zero D),dlog2_h,Nat.mul_one,← Complex.exp_nat_mul]
    have ex : (e:ℂ)*(2*Real.pi*Complex.I*(k.val:ℂ)/((D.q^2-1:ℕ):ℂ)) =
        ((k.val/(D.q-1):ℕ):ℂ)*(Real.pi*Complex.I) := by
      rw [hden]; nth_rw 1 [hquo]; field_simp; ring
    rw [ex,Complex.exp_nat_mul,Complex.exp_pi_mul_I]


lemma sign_cast (D : FieldData) (j : ℕ) : (signBit D j : ℂ) =
    if D.q%2=0 then 1 else (-1:ℂ)^j := by
  by_cases he : D.q%2=0 <;> simp [signBit,he]

lemma chi_sign' (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    D.chi α (-1) = (signBit D α.val : ℂ) := (chi_sign D hq α).trans (sign_cast D _).symm

lemma amplitudes (D : FieldData) (hq : 2 < D.q) (α : D.Lab) :
    plus D α = posWeight D α ∧ minus D α = detWeight D α := by
  simp [plus,minus,signed,posWeight,detWeight,chi_sign' D hq]

lemma scaled_split (D : FieldData) (hq : 2 < D.q) {γ α δ η : D.Lab} (hα : 2*α=γ)
    (hδη : δ+η=γ) (hne : δ≠α) :
    D.chi (γ-α) (-1) * (D.gauss (δ-α)*D.gauss (η-α)) =
      (signBit D δ.val : ℂ)*D.q := by
  have he : η-α=-(δ-α) := by linear_combination hδη - hα
  have hga : γ-α=α := by linear_combination -hα
  rw [he,gauss_mul_gauss_neg D hq,if_neg (sub_ne_zero.mpr hne),hga,← mul_assoc,
    ← chi_add_lab,add_sub_cancel,chi_sign' D hq]

lemma closed (D : FieldData) (hq : 2 < D.q) (γ α : D.Lab) (ha : 2*α=γ) (o : Out D) :
    normal D γ α o = (columnSign D α o : ℂ)*(columnWeight D γ α o : ℂ) := by
  obtain ⟨hp,hm⟩ := amplitudes D hq α
  have hga : γ-α=α := by linear_combination -ha
  rcases o with (δ | δ | ab | k) | μ
  · by_cases h : δ=α <;> simp [normal,target,det,eO,AGammaExt,FieldData.AGamma,
      columnSign,columnWeight,h,hm]
  · by_cases h : 2*δ=γ
    · by_cases hs : δ=α
      · subst δ
        simp [normal,target,det,eO,AGammaExt,FieldData.AGamma,columnSign,columnWeight,ha,
          hga,gauss_zero,chi_sign' D hq,hp,isqrt]
        ring
      · have hh := scaled_split D hq ha (δ := δ) (η := δ) (by simpa [two_mul] using h) hs
        simp only [normal,target,det,eO,Pi.add_apply,Pi.smul_apply,smul_eq_mul,AGammaExt,
          Matrix.of_apply,FieldData.AGamma,columnSign,columnWeight,if_pos h,if_neg hs,
          Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,↓reduceIte,mul_zero,add_zero,Complex.ofReal_neg,Complex.ofReal_mul,
          Complex.ofReal_natCast,hp,isqrt,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one]
        linear_combination -((posWeight D α:ℂ)*((D.q:ℂ)-1)⁻¹*(Real.sqrt ((D.q:ℝ)+1):ℂ)⁻¹)*hh
    · simp [normal,target,det,eO,AGammaExt,FieldData.AGamma,columnSign,columnWeight,h]
  · by_cases h : ab.1.1+ab.1.2=γ
    · have hs : ab.1.1≠α := by
        intro he
        have h2 : ab.1.2=α := by rw [he] at h; linear_combination h-ha
        have bad := ab.2
        rw [he,h2] at bad
        exact lt_irrefl _ bad
      have hh := scaled_split D hq ha h hs
      simp only [normal,target,det,eO,Pi.add_apply,Pi.smul_apply,smul_eq_mul,AGammaExt,
        Matrix.of_apply,FieldData.AGamma,columnSign,columnWeight,if_pos h,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,↓reduceIte,
        mul_zero,add_zero,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_natCast,hp,
        isqrt,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one]
      linear_combination -((posWeight D α:ℂ)*((D.q:ℂ)-1)⁻¹*(Real.sqrt (D.q:ℝ):ℂ)⁻¹)*hh
    · simp [normal,target,det,eO,AGammaExt,FieldData.AGamma,columnSign,columnWeight,h]
  · by_cases h : D.restrLab k.1=γ
    · have hk : shifted D k.1 α ≠ 0 := cusp_shift_ne_zero D hq k α
      have hr : D.restrLab (shifted D k.1 α)=0 := by
        simp only [shifted,restrLab_add,h,restrLab_q_add_one_mul]
        linear_combination -ha
      have hgs := theta_trace_phase D hq hk hr
      rw [← sign_cast] at hgs
      simp only [normal,target,det,eO,Pi.add_apply,Pi.smul_apply,smul_eq_mul,AGammaExt,
        Matrix.of_apply,FieldData.AGamma,columnSign,columnWeight,if_pos h,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,↓reduceIte,
        mul_zero,add_zero,Complex.ofReal_mul,Complex.ofReal_natCast,hp,gaussQ2_shifted,hga,
        chi_sign' D hq,isqrt,Complex.ofReal_inv]
      change _ * (_ * D.gaussQ2 (D.theta (shifted D k.1 α))) = _
      rw [hgs]; ring
    · simp [normal,target,det,eO,AGammaExt,FieldData.AGamma,columnSign,columnWeight,h]
  · simp [normal,target,det,eO,AGammaExt,columnSign,columnWeight]

end ExceptionalSigns

theorem solution (D : FieldData) (hq : 2 < D.q) (γ α : D.Lab) (ha : 2*α=γ) (o : Out D) :
    normal D γ α o = (columnSign D α o : ℂ)*(columnWeight D γ α o : ℂ) := ExceptionalSigns.closed D hq γ α ha o
