-- Prove2me | solution 1 for CommutativeRankNC.Approximation.Aux.lemma_2_1_algebra
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:21.406806+00:00
-- url     : https://prove2.me/submissions/9ea5a7da-d5f6-4ded-ba2f-26776ef57530

import Definitions.hex_a6.hex_d2.Def_CommutativeRankNC_Approximation_ConstructionCodes
open Polynomial
namespace CommutativeRankNC.Approximation
theorem sg_testBit_sum (c : ℕ → ℕ) (hc : ∀ j, c j ≤ 1) :
    ∀ d j, (∑ i ∈ Finset.range d, c i * 2 ^ i).testBit j = decide (j < d ∧ c j = 1) ∧
      ∑ i ∈ Finset.range d, c i * 2 ^ i < 2 ^ d := by
  intro d
  induction d with
  | zero => intro j; simp
  | succ d ih =>
    intro j
    obtain ⟨h1, h2⟩ := ih j
    have hlt : ∑ i ∈ Finset.range d, c i * 2 ^ i < 2 ^ d := h2
    rw [Finset.sum_range_succ]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hc d) with h | h
    · rw [h]; simp only [zero_mul, add_zero]
      refine ⟨?_, lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
      rw [h1]
      by_cases hj : j = d
      · subst hj; simp [h]
      · simp only [decide_eq_decide]; constructor
        · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
        · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    · rw [h, one_mul, add_comm]
      refine ⟨?_, by rw [pow_succ]; omega⟩
      rcases lt_trichotomy j d with hj | hj | hj
      · rw [Nat.testBit_two_pow_add_gt hj, h1]
        simp only [decide_eq_decide]; constructor
        · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
        · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
      · subst hj; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; simp [h]
      · rw [Nat.testBit_lt_two_pow]
        · simp; omega
        · calc 2 ^ d + ∑ i ∈ Finset.range d, c i * 2 ^ i < 2 ^ (d+1) := by rw [pow_succ]; omega
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
theorem sg_deg_pos (m : ℕ) : 1 ≤ fieldDegree m := by
  unfold fieldDegree
  have h : 2 ≤ max 2 m := le_max_left _ _
  by_contra hc
  push Not at hc
  have h0 : Nat.clog 2 (max 2 m) = 0 := by omega
  have := Nat.le_pow_clog (b := 2) (by norm_num) (max 2 m)
  rw [h0] at this; simp at this; try omega
theorem sg_m_le_card (m : ℕ) : max 2 m ≤ fieldCard m :=
  Nat.le_pow_clog (by norm_num) _
theorem sg_two_le_card (m : ℕ) : 2 ≤ fieldCard m := le_trans (le_max_left _ _) (sg_m_le_card m)
theorem sg_card_eq (m : ℕ) : fieldCard m = 2 ^ fieldDegree m := rfl
theorem sg_rep_coeff (m a j : ℕ) : (fieldRepresentative m a).coeff j =
    if j < fieldDegree m ∧ a.testBit j = true then 1 else 0 := by
  unfold fieldRepresentative
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j < fieldDegree m
  · rw [Finset.sum_eq_single j]
    · by_cases hb : a.testBit j <;> simp [hj, hb]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hj'; simp at hj'; omega
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro b hb; simp at hb; have : j ≠ b := by omega
      simp [this]
theorem sg_rep_degree_lt (m a : ℕ) : (fieldRepresentative m a).degree < fieldDegree m := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj; rw [sg_rep_coeff]; simp; omega
theorem sg_zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide
theorem sg_pack_eq (m : ℕ) (p : (ZMod 2)[X]) : packField m p =
    ∑ j ∈ Finset.range (fieldDegree m), (p.coeff j).val * 2 ^ j := by
  unfold packField
  apply Nat.mod_eq_of_lt
  rw [sg_card_eq]
  exact (sg_testBit_sum (fun j => (p.coeff j).val) (fun j => by
    have := ZMod.val_lt (p.coeff j); omega) _ 0).2
theorem sg_pack_lt (m : ℕ) (p : (ZMod 2)[X]) : packField m p < fieldCard m := by
  unfold packField; exact Nat.mod_lt _ (by have := sg_two_le_card m; omega)
theorem sg_rep_pack (m : ℕ) (p : (ZMod 2)[X]) (hp : p.degree < fieldDegree m) :
    fieldRepresentative m (packField m p) = p := by
  ext j
  rw [sg_rep_coeff, sg_pack_eq]
  rw [(sg_testBit_sum (fun j => (p.coeff j).val) (fun j => by
    have := ZMod.val_lt (p.coeff j); omega) _ j).1]
  by_cases hj : j < fieldDegree m
  · rcases sg_zmod2_cases (p.coeff j) with h | h <;> simp [hj, h] <;> rfl
  · rw [degree_lt_iff_coeff_zero] at hp
    rw [hp j (by omega)]; simp [hj]
theorem sg_rep_inj (m a b : ℕ) (ha : a < fieldCard m) (hb : b < fieldCard m)
    (h : fieldRepresentative m a = fieldRepresentative m b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < fieldDegree m
  · have := congrArg (fun p => p.coeff j) h
    simp only [sg_rep_coeff, hj, true_and] at this
    by_cases h1 : a.testBit j <;> by_cases h2 : b.testBit j <;> simp_all
  · rw [Nat.testBit_lt_two_pow, Nat.testBit_lt_two_pow]
    · exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem sg_pack_rep (m a : ℕ) (ha : a < fieldCard m) :
    packField m (fieldRepresentative m a) = a :=
  sg_rep_inj m _ _ (sg_pack_lt _ _) ha (sg_rep_pack m _ (sg_rep_degree_lt m a))
theorem sg_binPoly_coeff (r a j : ℕ) : (binaryPolynomial r a).coeff j =
    (if j = r then 1 else 0) + (if j < r ∧ a.testBit j = true then 1 else 0) := by
  unfold binaryPolynomial
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  congr 1
  by_cases hj : j < r
  · rw [Finset.sum_eq_single j]
    · by_cases hb : a.testBit j <;> simp [hj, hb]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hj'; simp at hj'; omega
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro b hb; simp at hb; have : j ≠ b := by omega
      simp [this]
theorem sg_binPoly_low_deg (r a : ℕ) : (∑ j ∈ Finset.range r,
    C (if a.testBit j then (1 : ZMod 2) else 0) * X ^ j).degree < (r : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro b hb; simp at hb
  rw [coeff_C_mul_X_pow]; have : j ≠ b := by omega
  simp [this]
theorem sg_binPoly_monic (r a : ℕ) : (binaryPolynomial r a).Monic :=
  monic_X_pow_add (sg_binPoly_low_deg r a)
theorem sg_binPoly_natDegree (r a : ℕ) : (binaryPolynomial r a).natDegree = r := by
  unfold binaryPolynomial
  rw [natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using sg_binPoly_low_deg r a
theorem sg_monic_eq_binPoly (h : (ZMod 2)[X]) (hm : h.Monic) :
    ∃ b < 2 ^ h.natDegree, h = binaryPolynomial h.natDegree b := by
  set d := h.natDegree
  have hc : ∀ j, (h.coeff j).val ≤ 1 := fun j => by have := ZMod.val_lt (h.coeff j); omega
  refine ⟨∑ j ∈ Finset.range d, (h.coeff j).val * 2 ^ j, (sg_testBit_sum _ hc d 0).2, ?_⟩
  ext j
  rw [sg_binPoly_coeff, (sg_testBit_sum _ hc d j).1]
  rcases lt_trichotomy j d with hj | hj | hj
  · rcases sg_zmod2_cases (h.coeff j) with e | e <;> simp [hj, e, Nat.ne_of_lt hj]; rfl
  · subst hj; have := hm.coeff_natDegree; simp [d] at this ⊢; exact this
  · rw [coeff_eq_zero_of_natDegree_lt hj]; simp [Nat.ne_of_gt hj]; try omega
theorem sg_range_drop (n d : ℕ) : d ∈ (List.range (n + 1)).drop 1 ↔ 1 ≤ d ∧ d ≤ n := by
  rw [List.range_succ_eq_map]
  simp only [List.drop_succ_cons, List.drop_zero, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, he, rfl⟩; omega
  · intro h; exact ⟨d - 1, by omega, by omega⟩
theorem sg_test_iff (r a : ℕ) (hr : 1 ≤ r) :
    passesIrreducibilityTest r a = true ↔ Irreducible (binaryPolynomial r a) := by
  have hmon := sg_binPoly_monic r a
  have hdeg := sg_binPoly_natDegree r a
  unfold passesIrreducibilityTest
  rw [List.all_eq_true]
  constructor
  · intro H
    rw [hmon.irreducible_iff_natDegree']
    refine ⟨?_, ?_⟩
    · intro h1; have := congrArg natDegree h1; simp [hdeg] at this; omega
    · intro f g hf hg hfg hgd
      rw [Finset.mem_Ioc, hdeg] at hgd
      obtain ⟨b, hb, hgb⟩ := sg_monic_eq_binPoly g hg
      have H1 := H g.natDegree ((sg_range_drop _ _).2 ⟨hgd.1, hgd.2⟩)
      rw [List.all_eq_true] at H1
      have H2 := H1 b (List.mem_range.2 hb)
      rw [← hgb] at H2
      simp only [ne_eq, decide_eq_true_eq] at H2
      apply H2
      rw [modByMonic_eq_zero_iff_dvd hg]
      exact ⟨f, by rw [← hfg, mul_comm]⟩
  · intro hirr d hd
    rw [sg_range_drop] at hd
    rw [List.all_eq_true]
    intro b _
    simp only [ne_eq, decide_eq_true_eq]
    intro h0
    rw [modByMonic_eq_zero_iff_dvd (sg_binPoly_monic d b)] at h0
    obtain ⟨c, hc⟩ := h0
    rcases hirr.isUnit_or_isUnit hc with hu | hu
    · have := natDegree_eq_zero_of_isUnit hu
      rw [sg_binPoly_natDegree] at this; omega
    · have hc0 := natDegree_eq_zero_of_isUnit hu
      have hne : c ≠ 0 := hu.ne_zero
      have := congrArg natDegree hc
      rw [natDegree_mul (sg_binPoly_monic d b).ne_zero hne, hdeg, sg_binPoly_natDegree, hc0] at this
      omega
theorem sg_exists_irreducible (r : ℕ) (hr : 1 ≤ r) :
    ∃ g : (ZMod 2)[X], g.Monic ∧ g.natDegree = r ∧ Irreducible g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 r)
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  refine ⟨minpoly (ZMod 2) α, minpoly.monic hint, ?_, minpoly.irreducible hint⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top']
  exact GaloisField.finrank 2 (by omega)
theorem sg_fieldPoly_props (m : ℕ) : (fieldPolynomial m).Monic ∧
    (fieldPolynomial m).natDegree = fieldDegree m ∧ Irreducible (fieldPolynomial m) := by
  have hr := sg_deg_pos m
  unfold fieldPolynomial fieldPolynomialCode
  refine ⟨sg_binPoly_monic _ _, sg_binPoly_natDegree _ _, ?_⟩
  obtain ⟨g, hgm, hgd, hgi⟩ := sg_exists_irreducible (fieldDegree m) hr
  obtain ⟨b, hb, hgb⟩ := sg_monic_eq_binPoly g hgm
  rw [hgd] at hb hgb
  have hpass : passesIrreducibilityTest (fieldDegree m) b = true :=
    (sg_test_iff _ _ hr).2 (hgb ▸ hgi)
  cases hf : (List.range (fieldCard m)).find? (passesIrreducibilityTest (fieldDegree m)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd hpass (hf b (List.mem_range.2 hb))
  | some a =>
    simp only [Option.getD_some]
    exact (sg_test_iff _ _ hr).1 (List.find?_some hf)
instance sg_fact (m : ℕ) : Fact (Irreducible (fieldPolynomial m)) := ⟨(sg_fieldPoly_props m).2.2⟩
abbrev SgK (m : ℕ) := AdjoinRoot (fieldPolynomial m)
noncomputable def sgφ (m a : ℕ) : SgK m := AdjoinRoot.mk _ (fieldRepresentative m a)
theorem sg_fdeg (m : ℕ) : (fieldPolynomial m).degree = (fieldDegree m : WithBot ℕ) := by
  rw [degree_eq_natDegree (sg_fieldPoly_props m).1.ne_zero, (sg_fieldPoly_props m).2.1]
theorem sg_rep_add (m a b : ℕ) : fieldRepresentative m (fieldAdd m a b) =
    fieldRepresentative m a + fieldRepresentative m b := by
  unfold fieldAdd
  apply sg_rep_pack
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt (sg_rep_degree_lt _ _) (sg_rep_degree_lt _ _))
theorem sg_rep_mul (m a b : ℕ) : fieldRepresentative m (fieldMul m a b) =
    (fieldRepresentative m a * fieldRepresentative m b) %ₘ fieldPolynomial m := by
  unfold fieldMul
  apply sg_rep_pack
  rw [← sg_fdeg]
  exact degree_modByMonic_lt _ (sg_fieldPoly_props m).1
theorem sg_add_lt (m a b : ℕ) : fieldAdd m a b < fieldCard m := sg_pack_lt _ _
theorem sg_mul_lt (m a b : ℕ) : fieldMul m a b < fieldCard m := sg_pack_lt _ _
theorem sg_φ_add (m a b : ℕ) : sgφ m (fieldAdd m a b) = sgφ m a + sgφ m b := by
  unfold sgφ; rw [sg_rep_add, map_add]
theorem sg_φ_mul (m a b : ℕ) : sgφ m (fieldMul m a b) = sgφ m a * sgφ m b := by
  unfold sgφ; rw [sg_rep_mul, ← map_mul, AdjoinRoot.mk_eq_mk]
  rw [show (fieldRepresentative m a * fieldRepresentative m b) %ₘ fieldPolynomial m -
      fieldRepresentative m a * fieldRepresentative m b =
      -(fieldPolynomial m * ((fieldRepresentative m a * fieldRepresentative m b) /ₘ
        fieldPolynomial m)) by
    have := modByMonic_add_div (fieldRepresentative m a * fieldRepresentative m b)
      (fieldPolynomial m)
    linear_combination this]
  exact (dvd_neg).2 (dvd_mul_right _ _)
theorem sg_rep_zero (m : ℕ) : fieldRepresentative m 0 = 0 := by
  ext j; rw [sg_rep_coeff]; simp
theorem sg_rep_one (m : ℕ) : fieldRepresentative m 1 = 1 := by
  ext j; rw [sg_rep_coeff, coeff_one]
  have := sg_deg_pos m
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp; omega
  · have : Nat.testBit 1 j = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))
    simp [this]; omega
theorem sg_φ_zero (m : ℕ) : sgφ m 0 = 0 := by unfold sgφ; rw [sg_rep_zero, map_zero]
theorem sg_φ_one (m : ℕ) : sgφ m 1 = 1 := by unfold sgφ; rw [sg_rep_one, map_one]
theorem sg_φ_inj (m a b : ℕ) (ha : a < fieldCard m) (hb : b < fieldCard m)
    (h : sgφ m a = sgφ m b) : a = b := by
  unfold sgφ at h
  rw [AdjoinRoot.mk_eq_mk] at h
  apply sg_rep_inj m a b ha hb
  rw [← sub_eq_zero]
  apply eq_zero_of_dvd_of_degree_lt h
  rw [sg_fdeg]
  exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (sg_rep_degree_lt _ _) (sg_rep_degree_lt _ _))
theorem sg_φ_surj (m : ℕ) (x : SgK m) : ∃ a < fieldCard m, sgφ m a = x := by
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    refine ⟨packField m (g %ₘ fieldPolynomial m), sg_pack_lt _ _, ?_⟩
    unfold sgφ
    rw [sg_rep_pack]
    · rw [AdjoinRoot.mk_eq_mk]
      rw [show g %ₘ fieldPolynomial m - g = -(fieldPolynomial m * (g /ₘ fieldPolynomial m)) by
        have := modByMonic_add_div g (fieldPolynomial m)
        linear_combination this]
      exact (dvd_neg).2 (dvd_mul_right _ _)
    · rw [← sg_fdeg]; exact degree_modByMonic_lt _ (sg_fieldPoly_props m).1
theorem sg_one_lt (m : ℕ) : 1 < fieldCard m := sg_two_le_card m
theorem sg_pow_lt (m a d : ℕ) : fieldPow m a d < fieldCard m := by
  cases d with
  | zero => exact sg_one_lt m
  | succ d => exact sg_mul_lt _ _ _
theorem sg_φ_pow (m a d : ℕ) : sgφ m (fieldPow m a d) = sgφ m a ^ d := by
  induction d with
  | zero => simp [fieldPow, sg_φ_one]
  | succ d ih => rw [fieldPow, sg_φ_mul, ih, pow_succ, mul_comm]
theorem sg_φ_foldl (m : ℕ) (l : List ℕ) (x : ℕ) :
    sgφ m (l.foldl (fieldAdd m) x) = sgφ m x + (l.map (sgφ m)).sum := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih => simp [List.foldl, ih, sg_φ_add, add_assoc]
theorem sg_foldl_lt (m : ℕ) (l : List ℕ) (x : ℕ) (hx : x < fieldCard m) :
    l.foldl (fieldAdd m) x < fieldCard m := by
  induction l generalizing x with
  | nil => simpa
  | cons y l ih => exact ih _ (sg_add_lt _ _ _)
theorem sg_bij (m : ℕ) : Function.Bijective (fun a : Fin (fieldCard m) => sgφ m a.val) :=
  ⟨fun a b h => Fin.ext (sg_φ_inj m _ _ a.2 b.2 h),
   fun x => by obtain ⟨a, ha, h⟩ := sg_φ_surj m x; exact ⟨⟨a, ha⟩, h⟩⟩
set_option warn.classDefReducibility false in
noncomputable def sgFintype (m : ℕ) : Fintype (SgK m) := Fintype.ofBijective _ (sg_bij m)
theorem sg_card (m : ℕ) : @Fintype.card (SgK m) (sgFintype m) = fieldCard m := by
  let := sgFintype m
  rw [← Fintype.card_of_bijective (sg_bij m)]; simp
theorem sg_pow_card (m : ℕ) (x : SgK m) : x ^ fieldCard m = x := by
  let := sgFintype m
  have := FiniteField.pow_card x
  rwa [sg_card] at this
instance sg_charP (m : ℕ) : CharP (SgK m) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (SgK m)).injective 2
theorem sg_two_eq_zero (m : ℕ) : (2 : SgK m) = 0 := by
  have := CharP.cast_eq_zero (SgK m) 2; simpa using this
theorem mile_inv (m a : ℕ) (ha : a < fieldCard m) (h0 : a ≠ 0) :
    fieldMul m a (fieldInv m a) = 1 := by
  have hne : sgφ m a ≠ 0 := by
    intro h
    rw [← sg_φ_zero m] at h
    exact h0 (sg_φ_inj m a 0 ha (by have := sg_one_lt m; omega) h)
  obtain ⟨b, hb, hbφ⟩ := sg_φ_surj m (sgφ m a)⁻¹
  have hmb : fieldMul m a b = 1 := by
    apply sg_φ_inj m _ _ (sg_mul_lt _ _ _) (sg_one_lt m)
    rw [sg_φ_mul, hbφ, sg_φ_one, mul_inv_cancel₀ hne]
  unfold fieldInv
  cases hf : (List.range (fieldCard m)).find? (fun b => decide (fieldMul m a b = 1)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hmb) (hf b (List.mem_range.2 hb))
  | some c =>
    have := List.find?_some hf
    simpa using this
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution (m : ℕ) (hm : 2 ≤ m) :
    (fieldPolynomial m).Monic ∧
    (fieldPolynomial m).natDegree = fieldDegree m ∧
    Irreducible (fieldPolynomial m) ∧
    (∀ a < fieldCard m, a ≠ 0 → fieldMul m a (fieldInv m a) = 1) :=
  ⟨(sg_fieldPoly_props m).1, (sg_fieldPoly_props m).2.1, (sg_fieldPoly_props m).2.2,
    fun a ha h0 => mile_inv m a ha h0⟩
