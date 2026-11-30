-- Prove2me | solution 1 for CommutativeRankNC.Approximation.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:34.816431+00:00
-- url     : https://prove2.me/submissions/8be2d2ec-851b-46be-9cdc-641e2e165deb

import Definitions.hex_ce.hex_8a.Def_CommutativeRankNC_Approximation_Signs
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
theorem sg_list_sum_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
noncomputable def sgT (m : ℕ) (x : SgK m) : SgK m := ∑ j ∈ Finset.range (fieldDegree m), x ^ (2 ^ j)
theorem sg_φ_rawTrace (m a : ℕ) : sgφ m (rawTrace m a) = sgT m (sgφ m a) := by
  unfold rawTrace
  rw [sg_φ_foldl, sg_φ_zero, zero_add, List.map_map]
  unfold sgT
  rw [← sg_list_sum_range]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [sg_φ_pow]
theorem sg_rawTrace_lt (m a : ℕ) : rawTrace m a < fieldCard m :=
  sg_foldl_lt _ _ _ (by have := sg_one_lt m; omega)
theorem sg_T_sq (m : ℕ) (x : SgK m) : sgT m x ^ 2 = sgT m x := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold sgT
  rw [sum_pow_char]
  obtain ⟨s, hs⟩ : ∃ s, fieldDegree m = s + 1 := ⟨fieldDegree m - 1, by have := sg_deg_pos m; omega⟩
  rw [hs, Finset.sum_range_succ, Finset.sum_range_succ']
  have hq : (x ^ 2 ^ s) ^ 2 = x := by
    rw [← pow_mul, ← pow_succ]; have := sg_pow_card m x; rwa [sg_card_eq, hs] at this
  rw [hq, pow_zero, pow_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, ← pow_succ]
theorem sg_T_01 (m : ℕ) (x : SgK m) : sgT m x = 0 ∨ sgT m x = 1 := by
  have h := sg_T_sq m x
  have : sgT m x * (sgT m x - 1) = 0 := by rw [mul_sub, ← pow_two, h]; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · left; exact h1
  · right; exact sub_eq_zero.1 h1
theorem sg_T_add (m : ℕ) (x y : SgK m) : sgT m (x + y) = sgT m x + sgT m y := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold sgT
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact add_pow_char_pow x y 2 j
theorem sg_T_zero (m : ℕ) : sgT m 0 = 0 := by
  unfold sgT; apply Finset.sum_eq_zero; intro j _; simp
theorem sg_traceBit_true (m a : ℕ) : traceBit m a = true ↔ sgT m (sgφ m a) = 1 := by
  unfold traceBit
  rw [decide_eq_true_iff, ← sg_φ_rawTrace, ← sg_φ_one m]
  exact ⟨fun h => by rw [h], fun h => sg_φ_inj m _ _ (sg_rawTrace_lt m a) (sg_one_lt m) h⟩
theorem sg_traceBit_false (m a : ℕ) : traceBit m a = false ↔ sgT m (sgφ m a) = 0 := by
  rw [← Bool.not_eq_true, sg_traceBit_true]
  rcases sg_T_01 m (sgφ m a) with h | h <;> simp [h]
theorem sg_rawTrace_eq (m a : ℕ) : rawTrace m a = if traceBit m a then 1 else 0 := by
  by_cases h : traceBit m a = true
  · rw [if_pos h]; unfold traceBit at h; simpa using h
  · rw [if_neg h]
    have h' : traceBit m a = false := by simpa using h
    rw [sg_traceBit_false, ← sg_φ_rawTrace, ← sg_φ_zero m] at h'
    exact sg_φ_inj m _ _ (sg_rawTrace_lt m a) (by have := sg_one_lt m; omega) h'
theorem sg_exists_T_ne (m : ℕ) : ∃ x : SgK m, sgT m x ≠ 0 := by
  let := sgFintype m
  by_contra hcon
  push Not at hcon
  set r := fieldDegree m
  have hr := sg_deg_pos m
  let P : (SgK m)[X] := ∑ j ∈ Finset.range r, X ^ (2 ^ j)
  have hev : ∀ x, P.eval x = sgT m x := by
    intro x; simp only [P, sgT, eval_finsetSum, eval_pow, eval_X]; rfl
  have hdeg : P.natDegree ≤ 2 ^ (r - 1) := by
    apply natDegree_sum_le_of_forall_le
    intro j hj; simp at hj
    rw [natDegree_X_pow]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP0 : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := id) Function.injective_id
    · intro x; simp [hev, hcon]
    · rw [sg_card]
      calc P.natDegree ≤ 2 ^ (r - 1) := hdeg
        _ < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hc : P.coeff (2 ^ (r - 1)) = 1 := by
    simp only [P, finsetSum_coeff, coeff_X_pow]
    rw [Finset.sum_eq_single (r - 1)]
    · simp
    · intro j _ hj
      have : 2 ^ (r - 1) ≠ 2 ^ j := fun h => hj (Nat.pow_right_injective (le_refl 2) h).symm
      simp [this]
    · intro h; simp at h; omega
  rw [hP0, coeff_zero] at hc
  exact zero_ne_one hc
theorem sg_traceBit_eq (m a : ℕ) : traceBit m a = decide (sgT m (sgφ m a) = 1) := by
  rw [Bool.eq_iff_iff, sg_traceBit_true, decide_eq_true_iff]
theorem sg_one_ne_zero (m : ℕ) : (1 : SgK m) ≠ 0 := one_ne_zero
theorem sg_traceBit_add (m a b : ℕ) :
    traceBit m (fieldAdd m a b) = Bool.xor (traceBit m a) (traceBit m b) := by
  rw [sg_traceBit_eq, sg_traceBit_eq, sg_traceBit_eq, sg_φ_add, sg_T_add]
  have h2 : (1 : SgK m) + 1 = 0 := by rw [one_add_one_eq_two, sg_two_eq_zero]
  rcases sg_T_01 m (sgφ m a) with h | h <;> rcases sg_T_01 m (sgφ m b) with h' | h' <;>
    simp [h, h', h2, (sg_one_ne_zero m).symm]
theorem sg_traceBit_zero (m : ℕ) : traceBit m 0 = false := by
  rw [sg_traceBit_false, sg_φ_zero, sg_T_zero]
theorem sg_exists_traceBit_true (m : ℕ) : ∃ a < fieldCard m, traceBit m a = true := by
  obtain ⟨x, hx⟩ := sg_exists_T_ne m
  obtain ⟨a, ha, rfl⟩ := sg_φ_surj m x
  refine ⟨a, ha, (sg_traceBit_true m a).2 ?_⟩
  rcases sg_T_01 m (sgφ m a) with h | h
  · exact absurd h hx
  · exact h
theorem sg_card_trace (m : ℕ) (b : Bool) :
    ((Finset.range (fieldCard m)).filter (fun a => traceBit m a = b)).card = fieldCard m / 2 := by
  obtain ⟨a0, ha0, h0⟩ := sg_exists_traceBit_true m
  have key : ∀ c : Bool, ((Finset.range (fieldCard m)).filter (fun a => traceBit m a = c)).card ≤
      ((Finset.range (fieldCard m)).filter (fun a => traceBit m a = !c)).card := by
    intro c
    apply Finset.card_le_card_of_injOn (fun a => fieldAdd m a a0)
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha ⊢
      refine ⟨sg_add_lt _ _ _, ?_⟩
      rw [sg_traceBit_add, ha.2, h0]; cases c <;> rfl
    · intro a ha a' ha' h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha ha'
      have := congrArg (sgφ m) h
      simp only [sg_φ_add] at this
      exact sg_φ_inj m _ _ ha.1 ha'.1 (add_right_cancel this)
  have hsum : ((Finset.range (fieldCard m)).filter (fun a => traceBit m a = b)).card +
      ((Finset.range (fieldCard m)).filter (fun a => traceBit m a = !b)).card = fieldCard m := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range (fieldCard m))
      (fun a => traceBit m a = b)
    rw [Finset.card_range] at this
    have e : (Finset.range (fieldCard m)).filter (fun a => ¬ traceBit m a = b) =
        (Finset.range (fieldCard m)).filter (fun a => traceBit m a = !b) := by
      apply Finset.filter_congr; intro a _; cases b <;> simp
    rw [e] at this; exact this
  have h1 := key b
  have h2 := key (!b)
  rw [Bool.not_not] at h2
  omega
theorem sg_card_even (m : ℕ) : 2 ^ (fieldDegree m - 1) = fieldCard m / 2 := by
  rw [sg_card_eq]
  obtain ⟨s, hs⟩ : ∃ s, fieldDegree m = s + 1 := ⟨fieldDegree m - 1, by have := sg_deg_pos m; omega⟩
  rw [hs, pow_succ]; simp
theorem sg_lemma_2_2 (m : ℕ) :
    (∀ a < fieldCard m, rawTrace m a = if traceBit m a then 1 else 0) ∧
    (∀ a < fieldCard m, ∀ b < fieldCard m,
      traceBit m (fieldAdd m a b) = Bool.xor (traceBit m a) (traceBit m b)) ∧
    (∀ a < fieldCard m, ∀ c : Bool,
      traceBit m (if c then a else 0) = (c && traceBit m a)) ∧
    (∃ a < fieldCard m, traceBit m a = true) ∧
    (∀ b : Bool, ∃ a < fieldCard m, traceBit m a = b) ∧
    ((Finset.range (fieldCard m)).filter (fun a => traceBit m a = false)).card =
      2 ^ (fieldDegree m - 1) ∧
    2 ^ (fieldDegree m - 1) = fieldCard m / 2 ∧
    ∀ b : Bool,
      (((Finset.range (fieldCard m)).filter (fun a => traceBit m a = b)).card : ℝ) /
        (fieldCard m : ℝ) = 1/2 := by
  refine ⟨fun a _ => sg_rawTrace_eq m a, fun a _ b _ => sg_traceBit_add m a b, ?_,
    sg_exists_traceBit_true m, ?_, ?_, sg_card_even m, ?_⟩
  · intro a _ c; cases c
    · simp [sg_traceBit_zero]
    · simp
  · intro b; cases b
    · exact ⟨0, by have := sg_one_lt m; omega, sg_traceBit_zero m⟩
    · exact sg_exists_traceBit_true m
  · rw [sg_card_trace, sg_card_even]
  · intro b
    rw [sg_card_trace]
    have h2 : (2 : ℕ) ∣ fieldCard m := by
      rw [← Nat.mul_div_cancel' (show 2 ∣ fieldCard m from ?_)]
      · exact dvd_mul_right _ _
      · rw [sg_card_eq]; exact dvd_pow_self 2 (by have := sg_deg_pos m; omega)
    rw [Nat.cast_div h2 (by norm_num)]
    have hq : (fieldCard m : ℝ) ≠ 0 := by have := sg_one_lt m; positivity
    field_simp; norm_num
theorem sg_fiber {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq W] (L : V →+ W) (hL : Function.Surjective L) (w : W) :
    (Finset.univ.filter (fun c => L c = w)).card * Fintype.card W = Fintype.card V := by
  have heq : ∀ w', (Finset.univ.filter (fun c => L c = w')).card =
      (Finset.univ.filter (fun c => L c = 0)).card := by
    intro w'
    obtain ⟨c0, hc0⟩ := hL w'
    apply Finset.card_nbij' (fun c => c - c0) (fun c => c + c0)
    · intro c hc; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      rw [map_sub, hc, hc0, sub_self]
    · intro c hc; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      rw [map_add, hc, hc0, zero_add]
    · intro c _; simp
    · intro c _; simp
  have h1 : Fintype.card V = ∑ b : W, (Finset.univ.filter (fun c => L c = b)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := L) (t := Finset.univ)
      (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [h1, heq w]
  simp only [heq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [mul_comm]
theorem sg_digits_inj (Q : ℕ) (hQ : 1 ≤ Q) : ∀ t a a', a < Q ^ t → a' < Q ^ t →
    (∀ j < t, (a / Q ^ j) % Q = (a' / Q ^ j) % Q) → a = a' := by
  intro t
  induction t with
  | zero => intro a a' ha ha' _; simp at ha ha'; omega
  | succ t ih =>
    intro a a' ha ha' h
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hd : a / Q = a' / Q := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [← pow_succ]
      · rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [← pow_succ]
      · intro j hj
        have := h (j+1) (by omega)
        rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
    rw [← Nat.div_add_mod a Q, ← Nat.div_add_mod a' Q, hd, h0]
theorem sg_φ_seedEval (m t a i : ℕ) : sgφ m (seedEvaluation m t a i) =
    ∑ j ∈ Finset.range t, sgφ m (seedCoefficient m a j) * sgφ m i ^ j := by
  unfold seedEvaluation
  rw [sg_φ_foldl, sg_φ_zero, zero_add, List.map_map, ← sg_list_sum_range]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [sg_φ_mul, sg_φ_pow]
theorem sg_seedEval_lt (m t a i : ℕ) : seedEvaluation m t a i < fieldCard m :=
  sg_foldl_lt _ _ _ (by have := sg_one_lt m; omega)
theorem sg_seedCoeff_lt (m a j : ℕ) : seedCoefficient m a j < fieldCard m :=
  Nat.mod_lt _ (by have := sg_one_lt m; omega)
noncomputable def sgL (m t s : ℕ) (x : Fin s → SgK m) : (Fin t → SgK m) →+ (Fin s → SgK m) where
  toFun c := fun l => ∑ j : Fin t, c j * x l ^ (j : ℕ)
  map_zero' := by funext l; simp
  map_add' c c' := by funext l; simp [add_mul, Finset.sum_add_distrib]
theorem sgL_surj (m t s : ℕ) (x : Fin s → SgK m) (hx : Function.Injective x) (hst : s ≤ t) :
    Function.Surjective (sgL m t s x) := by
  intro w
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; exact ⟨0, funext fun l => l.elim0⟩
  let P := Lagrange.interpolate (Finset.univ : Finset (Fin s)) x w
  refine ⟨fun j => P.coeff j, ?_⟩
  funext l
  have hdeg : P.natDegree < t := by
    by_cases hP : P = 0
    · rw [hP]; simp; omega
    · have := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin s))) (v := x) w
        (hx.injOn)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := (natDegree_lt_iff_degree_lt hP).2 this
      omega
  show ∑ j : Fin t, P.coeff j * x l ^ (j : ℕ) = w l
  rw [Fin.sum_univ_eq_sum_range (fun j => P.coeff j * x l ^ j) t, ← eval_eq_sum_range' hdeg]
  exact Lagrange.eval_interpolate_at_node w hx.injOn (Finset.mem_univ l)
theorem sg_count (m t s : ℕ) (p : Fin s → ℕ) (hp : ∀ j, p j < fieldCard m)
    (hinj : Function.Injective p) (hst : s ≤ t) (y : Fin s → ℕ) (hy : ∀ j, y j < fieldCard m) :
    ((Finset.range (fieldCard m ^ t)).filter
      (fun a => ∀ j, seedEvaluation m t a (p j) = y j)).card * fieldCard m ^ s =
      fieldCard m ^ t := by
  classical
  letI := sgFintype m
  set q := fieldCard m
  have hq1 := sg_one_lt m
  let x : Fin s → SgK m := fun l => sgφ m (p l)
  have hx : Function.Injective x := fun l l' h => hinj (sg_φ_inj m _ _ (hp l) (hp l') h)
  let cv : ℕ → (Fin t → SgK m) := fun a j => sgφ m (seedCoefficient m a j)
  let s0 := Finset.range (q ^ t)
  have hcv : Set.InjOn cv s0 := by
    intro a ha a' ha' h
    simp only [s0, Finset.coe_range, Set.mem_Iio] at ha ha'
    apply sg_digits_inj q (by omega) t a a' ha ha'
    intro j hj
    exact sg_φ_inj m _ _ (sg_seedCoeff_lt m a j) (sg_seedCoeff_lt m a' j) (congrFun h ⟨j, hj⟩)
  have himg : s0.image cv = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hcv, Finset.card_range, Fintype.card_fun, sg_card,
      Fintype.card_fin]
  let w : Fin s → SgK m := fun l => sgφ m (y l)
  have hcond : s0.filter (fun a => ∀ j, seedEvaluation m t a (p j) = y j) =
      s0.filter (fun a => sgL m t s x (cv a) = w) := by
    apply Finset.filter_congr
    intro a _
    constructor
    · intro h; funext l
      show ∑ j : Fin t, sgφ m (seedCoefficient m a j) * x l ^ (j : ℕ) = sgφ m (y l)
      rw [← h l, sg_φ_seedEval, Fin.sum_univ_eq_sum_range
        (fun j => sgφ m (seedCoefficient m a j) * x l ^ j) t]
    · intro h l
      apply sg_φ_inj m _ _ (sg_seedEval_lt _ _ _ _) (hy l)
      have := congrFun h l
      show sgφ m (seedEvaluation m t a (p l)) = w l
      rw [← this, sg_φ_seedEval]
      show _ = ∑ j : Fin t, sgφ m (seedCoefficient m a j) * x l ^ (j : ℕ)
      rw [Fin.sum_univ_eq_sum_range (fun j => sgφ m (seedCoefficient m a j) * x l ^ j) t]
  have hcard : (s0.filter (fun a => sgL m t s x (cv a) = w)).card =
      (Finset.univ.filter (fun c => sgL m t s x c = w)).card := by
    rw [← Finset.card_image_of_injOn (hcv.mono (Finset.filter_subset _ _)), ← Finset.filter_image (p := fun c => sgL m t s x c = w),
      himg]
  have hf := sg_fiber (sgL m t s x) (sgL_surj m t s x hx hst) w
  rw [Fintype.card_fun, Fintype.card_fun, sg_card, Fintype.card_fin, Fintype.card_fin] at hf
  show (s0.filter (fun a => ∀ j, seedEvaluation m t a (p j) = y j)).card * q ^ s = q ^ t
  rw [hcond, hcard]; exact hf
theorem sg_lemma_2_3 (m t : ℕ) (α : Fin m ↪ Fin (fieldCard m)) :
    ∀ s : ℕ, s ≤ t → ∀ (I : Fin s ↪ Fin m) (y : Fin s → Fin (fieldCard m)),
      (((Finset.range (seedCard m t)).filter (fun a =>
        ∀ j, seedEvaluation m t a (α (I j)).val = (y j).val)).card : ℝ) /
          (seedCard m t : ℝ) = (fieldCard m : ℝ) ^ (-(s : ℤ)) := by
  intro s hst I y
  have h := sg_count m t s (fun j => (α (I j)).val) (fun j => (α (I j)).2)
    (fun j j' h => I.injective (α.injective (Fin.ext h))) hst (fun j => (y j).val) (fun j => (y j).2)
  unfold seedCard
  have hq : (0 : ℝ) < fieldCard m := by have := sg_one_lt m; positivity
  have h' : ((((Finset.range (fieldCard m ^ t)).filter (fun a =>
        ∀ j, seedEvaluation m t a (α (I j)).val = (y j).val)).card : ℕ) : ℝ) * (fieldCard m : ℝ) ^ s =
      (fieldCard m : ℝ) ^ t := by exact_mod_cast h
  rw [zpow_neg, zpow_natCast, Nat.cast_pow, div_eq_iff (by positivity), ← h']
  field_simp
theorem sg_countP_range (p : ℕ → Bool) (Q : ℕ) :
    (List.range Q).countP p = ((Finset.range Q).filter (fun a => p a = true)).card := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p Q = true
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]; simp [h]
    · rw [if_neg h]; simp [h]
theorem sg_unbiased (m t : ℕ) (α : Fin m ↪ Fin (fieldCard m)) :
    TWiseUnbiased t (signWeightAt m t (fun i => (α i).val)) := by
  classical
  have hq1 := sg_one_lt m
  set Q := seedCard m t with hQ
  have hQpos : (0 : ℝ) < Q := by rw [hQ]; unfold seedCard; positivity
  set f := signSeedAt m t (fun i => (α i).val) with hf
  have hw : ∀ e, signWeightAt m t (fun i => (α i).val) e =
      (((Finset.range Q).filter (fun a => f a = e)).card : ℝ) / Q := by
    intro e; unfold signWeightAt; rw [sg_countP_range]; simp [hf, hQ]
  refine ⟨⟨fun e => by rw [hw]; positivity, ?_⟩, ?_⟩
  · simp only [hw]
    rw [← Finset.sum_div, div_eq_one_iff_eq hQpos.ne']
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.range Q) (t := Finset.univ)
      (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Finset.card_range] at this
    exact_mod_cast this.symm
  · intro s hst I δ
    simp only [hw]
    rw [← Finset.sum_filter, ← Finset.sum_div]
    set C : SignVector m → Prop := fun e => ∀ j, e (I j) = δ j
    set S := (Finset.range Q).filter (fun a => C (f a))
    have h1 : ∑ e ∈ Finset.univ.filter C, (((Finset.range Q).filter (fun a => f a = e)).card : ℝ) =
        (S.card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := Finset.univ.filter C)
        (by intro a ha; simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha
            simp [ha.2])
      rw [this]; push_cast
      apply Finset.sum_congr rfl
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      congr 2
      simp only [S, Finset.filter_filter]
      apply Finset.filter_congr
      intro a _; constructor
      · intro h; exact ⟨h ▸ he, h⟩
      · rintro ⟨_, h⟩; exact h
    rw [h1]
    let p : Fin s → ℕ := fun j => (α (I j)).val
    let ev : ℕ → (Fin s → ℕ) := fun a j => seedEvaluation m t a (p j)
    let Y : Finset (Fin s → ℕ) := Fintype.piFinset (fun j => (Finset.range (fieldCard m)).filter
      (fun a => traceBit m a = δ j))
    have hS : S.card = ∑ y ∈ Y, ((Finset.range Q).filter (fun a => ∀ j, ev a j = y j)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := ev) (s := S) (t := Y)]
      · apply Finset.sum_congr rfl
        intro y hy
        simp only [Y, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_range] at hy
        congr 1
        simp only [S, Finset.filter_filter]
        apply Finset.filter_congr
        intro a _; constructor
        · rintro ⟨_, h⟩ j; rw [h]
        · intro h; refine ⟨?_, funext h⟩
          intro j; show traceBit m (seedEvaluation m t a (α (I j)).val) = δ j
          have := h j; simp only [ev, p] at this; rw [this]; exact (hy j).2
      · intro a ha
        simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨sg_seedEval_lt _ _ _ _, ha.2 j⟩
    have hfib : ∀ y ∈ Y, ((Finset.range Q).filter (fun a => ∀ j, ev a j = y j)).card * (fieldCard m) ^ s =
        (fieldCard m) ^ t := by
      intro y hy
      simp only [Y, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_range] at hy
      exact sg_count m t s p (fun j => (α (I j)).2)
        (fun j j' h => I.injective (α.injective (Fin.ext h))) hst y (fun j => (hy j).1)
    have hY : Y.card = ((fieldCard m) / 2) ^ s := by
      simp only [Y, Fintype.card_piFinset, sg_card_trace, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hSq : S.card * (fieldCard m) ^ s = ((fieldCard m) / 2) ^ s * (fieldCard m) ^ t := by
      rw [hS, Finset.sum_mul, Finset.sum_congr rfl hfib, Finset.sum_const, hY, smul_eq_mul]
    have h2 : (2 : ℕ) ∣ (fieldCard m) := by
      rw [sg_card_eq]; exact dvd_pow_self 2 (by have := sg_deg_pos m; omega)
    have hqR : (0 : ℝ) < (fieldCard m) := by positivity
    have hSqR : (S.card : ℝ) * ((fieldCard m) : ℝ) ^ s = (((fieldCard m) : ℝ) / 2) ^ s * ((fieldCard m) : ℝ) ^ t := by
      have := congrArg (fun z : ℕ => (z : ℝ)) hSq
      simp only [Nat.cast_mul, Nat.cast_pow] at this
      rw [this, Nat.cast_div h2 (by norm_num)]; norm_num
    rw [hQ]; unfold seedCard
    rw [Nat.cast_pow, div_eq_iff (by positivity), zpow_neg, zpow_natCast]
    have hqs : (0 : ℝ) < ((fieldCard m) : ℝ) ^ s := by positivity
    apply mul_right_cancel₀ hqs.ne'
    rw [hSqR, div_pow]
    field_simp
theorem sg_signWeight_unbiased (m t : ℕ) : TWiseUnbiased t (signWeight m t) := by
  have := sg_unbiased m t ⟨fun i => ⟨i.val, lt_of_lt_of_le i.2
    (le_trans (le_max_right _ _) (sg_m_le_card m))⟩, fun i j h => by
      simp only [Fin.mk.injEq] at h; exact Fin.ext h⟩
  exact this
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution (m : ℕ) (hm : 2 ≤ m) :
    (∀ a < fieldCard m, rawTrace m a = if traceBit m a then 1 else 0) ∧
    (∀ a < fieldCard m, ∀ b < fieldCard m,
      traceBit m (fieldAdd m a b) = Bool.xor (traceBit m a) (traceBit m b)) ∧
    (∀ a < fieldCard m, ∀ c : Bool,
      traceBit m (if c then a else 0) = (c && traceBit m a)) ∧
    (∃ a < fieldCard m, traceBit m a = true) ∧
    (∀ b : Bool, ∃ a < fieldCard m, traceBit m a = b) ∧
    ((Finset.range (fieldCard m)).filter (fun a => traceBit m a = false)).card =
      2 ^ (fieldDegree m - 1) ∧
    2 ^ (fieldDegree m - 1) = fieldCard m / 2 ∧
    ∀ b : Bool,
      (((Finset.range (fieldCard m)).filter (fun a => traceBit m a = b)).card : ℝ) /
        (fieldCard m : ℝ) = 1/2 :=
  sg_lemma_2_2 m
