-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:55:13.858983+00:00
-- url     : https://prove2.me/submissions/7aad9f92-b99a-4e3d-922d-b842be3e24ff

import Definitions.hex_26.hex_3a.Def_AutomaticSelfReduction_Lifting_Discrepancy
open scoped BigOperators
open Classical
set_option linter.unusedSectionVars false
namespace FINLib
open AutomaticSelfReduction.Lifting
variable {L : Type*} [Fintype L] [DecidableEq L] {δ : ℕ}
theorem tp_nonneg {p : Fin δ → L → ℝ} (hp : IsProbVectors p) (Z : Fin δ → L) :
    0 ≤ tupleProb p Z := Finset.prod_nonneg fun i _ => hp.1 i _
theorem p_le_one {p : Fin δ → L → ℝ} (hp : IsProbVectors p) (i : Fin δ) (ℓ : L) : p i ℓ ≤ 1 := by
  rw [← hp.2 i]
  exact Finset.single_le_sum (fun l _ => hp.1 i l) (Finset.mem_univ ℓ)
theorem prod_expect (p h : Fin δ → L → ℝ) :
    ∑ Z : Fin δ → L, tupleProb p Z * ∏ k, h k (Z k) = ∏ k, ∑ x, p k x * h k x := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  unfold tupleProb
  rw [← Finset.prod_mul_distrib]
theorem sum_tp {p : Fin δ → L → ℝ} (hp : IsProbVectors p) : ∑ Z, tupleProb p Z = 1 := by
  have := prod_expect p (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at this
  rw [this]
  simp [hp.2]
theorem sum_ne (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (i : Fin δ) (a : L) :
    ∑ ℓ, (if a ≠ ℓ then p i ℓ else 0) = 1 - p i a := by
  have h1 : ∀ ℓ, (if a ≠ ℓ then p i ℓ else 0) = p i ℓ - (if a = ℓ then p i ℓ else 0) := by
    intro ℓ; by_cases h : a = ℓ <;> simp [h]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, hp.2 i]
theorem tp_update (p : Fin δ → L → ℝ) (C : Fin δ → L) (i : Fin δ) (ℓ : L) :
    tupleProb p (Function.update C i ℓ) = p i ℓ * ∏ j ∈ Finset.univ.erase i, p j (C j) := by
  unfold tupleProb
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
theorem tp_eq (p : Fin δ → L → ℝ) (C : Fin δ → L) (i : Fin δ) :
    tupleProb p C = p i (C i) * ∏ j ∈ Finset.univ.erase i, p j (C j) := by
  have := tp_update p C i (C i)
  rwa [Function.update_eq_self] at this
theorem exch (i : Fin δ) (F : (Fin δ → L) → L → ℝ) :
    ∑ C, ∑ ℓ, F C ℓ = ∑ Z, ∑ ℓ', F (Function.update Z i ℓ') (Z i) := by
  let e : (Fin δ → L) × L ≃ (Fin δ → L) × L :=
    { toFun := fun x => (Function.update x.1 i x.2, x.1 i)
      invFun := fun x => (Function.update x.1 i x.2, x.1 i)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e (fun x => F (e x).1 (e x).2) (fun x => F x.1 x.2) (fun x => rfl)).symm
noncomputable def W (p : Fin δ → L → ℝ) (V : Set (Fin δ → L)) (Z : Fin δ → L) : ℝ :=
  ∑ i, ∑ ℓ', if Function.update Z i ℓ' ∈ V ∧ Z i ≠ ℓ' then p i ℓ' else 0
theorem key_identity (p : Fin δ → L → ℝ) (hp : IsProbVectors p) (V : Set (Fin δ → L)) :
    ∑ C, (if C ∈ V then tupleProb p C * disc p C else 0) = ∑ Z, tupleProb p Z * W p V Z := by
  have step : ∀ i : Fin δ, ∑ C, (if C ∈ V then tupleProb p C * (1 - p i (C i)) else 0) =
      ∑ Z, tupleProb p Z * ∑ ℓ', (if Function.update Z i ℓ' ∈ V ∧ Z i ≠ ℓ' then p i ℓ' else 0) := by
    intro i
    have h1 : ∀ C, (if C ∈ V then tupleProb p C * (1 - p i (C i)) else 0) =
        ∑ ℓ, (if C ∈ V ∧ C i ≠ ℓ then p i (C i) * tupleProb p (Function.update C i ℓ) else 0) := by
      intro C
      by_cases hC : C ∈ V
      · simp only [hC, if_true, true_and]
        have : ∀ ℓ, (if C i ≠ ℓ then p i (C i) * tupleProb p (Function.update C i ℓ) else 0) =
            p i (C i) * (∏ j ∈ Finset.univ.erase i, p j (C j)) * (if C i ≠ ℓ then p i ℓ else 0) := by
          intro ℓ; rw [tp_update]; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun ℓ _ => this ℓ, ← Finset.mul_sum, sum_ne p hp, tp_eq p C i]
        try ring
      · simp [hC]
    rw [Finset.sum_congr rfl fun C _ => h1 C, exch i]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self, ne_comm (a := ℓ')]
    split_ifs <;> ring
  unfold disc W
  have : ∀ C, (if C ∈ V then tupleProb p C * ∑ i, (1 - p i (C i)) else 0) =
      ∑ i, (if C ∈ V then tupleProb p C * (1 - p i (C i)) else 0) := by
    intro C; split_ifs
    · rw [Finset.mul_sum]
    · simp
  rw [Finset.sum_congr rfl fun C _ => this C, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ => step i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [Finset.mul_sum]
theorem W_nonneg {p : Fin δ → L → ℝ} (hp : IsProbVectors p) (V : Set (Fin δ → L)) (Z : Fin δ → L) :
    0 ≤ W p V Z :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ℓ _ => by split_ifs; exact hp.1 _ _; exact le_rfl
theorem W_le_disc {p : Fin δ → L → ℝ} (hp : IsProbVectors p) (V : Set (Fin δ → L)) (Z : Fin δ → L) :
    W p V Z ≤ disc p Z := by
  unfold W disc
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sum_ne p hp i (Z i)]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  by_cases h : Z i ≠ ℓ
  · split_ifs <;> simp_all [hp.1]
  · split_ifs <;> simp_all
theorem W_zero {p : Fin δ → L → ℝ} (V : Set (Fin δ → L))
    (hsep : ∀ Z ∈ V, ∀ i ℓ', Z i ≠ ℓ' → Function.update Z i ℓ' ∉ V) (Z : Fin δ → L) (hZ : Z ∈ V) :
    W p V Z = 0 := by
  unfold W
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun ℓ _ => ?_
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact hsep Z hZ i ℓ h2 h1
theorem lower {p : Fin δ → L → ℝ} (hp : IsProbVectors p) (V : Set (Fin δ → L)) (m : ℝ)
    (hm : ∀ C ∈ V, m ≤ disc p C) :
    m * ∑ Z, (if Z ∈ V then tupleProb p Z else 0) ≤ ∑ Z, tupleProb p Z * W p V Z := by
  rw [← key_identity p hp V, Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  split_ifs with h
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm Z h) (tp_nonneg hp Z)
  · simp
theorem split_one {p : Fin δ → L → ℝ} (hp : IsProbVectors p) (V : Set (Fin δ → L)) :
    ∑ Z, (if Z ∈ V then tupleProb p Z else 0) = 1 - ∑ Z, (if Z ∉ V then tupleProb p Z else 0) := by
  rw [← sum_tp hp, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases h : Z ∈ V <;> simp [h]
theorem count_tupleMs (Z : Fin δ → L) (a : L) :
    (tupleMs Z).count a = ∑ j, if a = Z j then 1 else 0 := by
  unfold tupleMs
  rw [Multiset.count_map, ← Finset.card_filter]
  rfl
theorem card_tupleMs (Z : Fin δ → L) : Multiset.card (tupleMs Z) = δ := by
  simp [tupleMs]
theorem two_natAbs_le (M N : Multiset L) (hc : Multiset.card M = Multiset.card N) (ℓ : L) :
    2 * Int.natAbs ((M.count ℓ : ℤ) - N.count ℓ) ≤
      ∑ a ∈ (M + N).toFinset, Int.natAbs ((M.count a : ℤ) - N.count a) := by
  by_cases hℓ : ℓ ∈ (M + N).toFinset
  · set S := (M + N).toFinset
    have hM : ∑ a ∈ S, (M.count a : ℤ) = Multiset.card M := by
      have := Multiset.sum_count_eq_card (s := S) (m := M) (fun a ha => by simp [S, ha])
      exact_mod_cast this
    have hN : ∑ a ∈ S, (N.count a : ℤ) = Multiset.card N := by
      have := Multiset.sum_count_eq_card (s := S) (m := N) (fun a ha => by simp [S, ha])
      exact_mod_cast this
    have h0 : ∑ a ∈ S, ((M.count a : ℤ) - N.count a) = 0 := by
      rw [Finset.sum_sub_distrib, hM, hN, hc, sub_self]
    have h2 := Finset.add_sum_erase S (fun a => ((M.count a : ℤ) - N.count a)) hℓ
    rw [h0] at h2
    have h3 := Finset.abs_sum_le_sum_abs (fun a => ((M.count a : ℤ) - N.count a)) (S.erase ℓ)
    have h4 := Finset.add_sum_erase S (fun a => |((M.count a : ℤ) - N.count a)|) hℓ
    have key : (2 * Int.natAbs ((M.count ℓ : ℤ) - N.count ℓ) : ℤ) ≤
        ∑ a ∈ S, (Int.natAbs ((M.count a : ℤ) - N.count a) : ℤ) := by
      simp only [Int.natCast_natAbs] at h4 ⊢
      have : |(M.count ℓ : ℤ) - N.count ℓ| = |∑ a ∈ S.erase ℓ, ((M.count a : ℤ) - N.count a)| := by
        rw [← abs_neg]; congr 1; linarith
      push_cast
      linarith
    exact_mod_cast key
  · have h1 : M.count ℓ = 0 := Multiset.count_eq_zero.2 (fun h => hℓ (by simp [h]))
    have h2 : N.count ℓ = 0 := Multiset.count_eq_zero.2 (fun h => hℓ (by simp [h]))
    simp [h1, h2]
theorem natAbs_le_dist (M N : Multiset L) (hc : Multiset.card M = Multiset.card N) (ℓ : L) :
    Int.natAbs ((M.count ℓ : ℤ) - N.count ℓ) ≤ multisetDist M N := by
  unfold multisetDist
  rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
  exact two_natAbs_le M N hc ℓ
theorem one_le_dist (M N : Multiset L) (hc : Multiset.card M = Multiset.card N) (hne : M ≠ N) :
    1 ≤ multisetDist M N := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, M.count ℓ ≠ N.count ℓ := by
    by_contra h
    push Not at h
    exact hne (Multiset.ext.2 h)
  refine le_trans ?_ (natAbs_le_dist M N hc ℓ)
  omega
theorem dist_le_hamming (Z Z' : Fin δ → L) :
    multisetDist (tupleMs Z) (tupleMs Z') ≤ (Finset.univ.filter fun j => Z j ≠ Z' j).card := by
  unfold multisetDist
  apply Nat.div_le_of_le_mul
  have key : (∑ a ∈ (tupleMs Z + tupleMs Z').toFinset,
      (Int.natAbs (((tupleMs Z).count a : ℤ) - (tupleMs Z').count a) : ℤ)) ≤
      2 * ((Finset.univ.filter fun j => Z j ≠ Z' j).card : ℤ) := by
    calc _ ≤ ∑ a, (Int.natAbs (((tupleMs Z).count a : ℤ) - (tupleMs Z').count a) : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = ∑ a, |∑ j, ((if a = Z j then 1 else 0 : ℤ) - (if a = Z' j then 1 else 0 : ℤ))| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Int.natCast_natAbs, count_tupleMs, count_tupleMs, Finset.sum_sub_distrib]
          push_cast; rfl
      _ ≤ ∑ a, ∑ j, |(if a = Z j then 1 else 0 : ℤ) - (if a = Z' j then 1 else 0 : ℤ)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, ∑ a, |(if a = Z j then 1 else 0 : ℤ) - (if a = Z' j then 1 else 0 : ℤ)| :=
          Finset.sum_comm
      _ = ∑ j, (if Z j ≠ Z' j then 2 else 0 : ℤ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : Z j = Z' j
          · simp [h]
          · have : ∀ a, |(if a = Z j then 1 else 0 : ℤ) - (if a = Z' j then 1 else 0 : ℤ)| =
                (if a = Z j then 1 else 0 : ℤ) + (if a = Z' j then 1 else 0 : ℤ) := by
              intro a
              by_cases h1 : a = Z j
              · have h2 : a ≠ Z' j := fun h2 => h (h1 ▸ h2)
                rw [if_pos h1, if_neg h2]; norm_num
              · by_cases h2 : a = Z' j
                · rw [if_neg h1, if_pos h2]; norm_num
                · rw [if_neg h1, if_neg h2]; norm_num
            rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_add_distrib]
            simp [h]
      _ = 2 * ((Finset.univ.filter fun j => Z j ≠ Z' j).card : ℤ) := by
          rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> norm_num
  have : (∑ a ∈ (tupleMs Z + tupleMs Z').toFinset,
      Int.natAbs (((tupleMs Z).count a : ℤ) - (tupleMs Z').count a)) ≤
      2 * (Finset.univ.filter fun j => Z j ≠ Z' j).card := by exact_mod_cast key
  linarith
theorem ms_update_ne (Z : Fin δ → L) (i : Fin δ) (ℓ' : L) (h : Z i ≠ ℓ') :
    tupleMs Z ≠ tupleMs (Function.update Z i ℓ') := by
  intro heq
  have hc := congrArg (fun M => M.count ℓ') heq
  simp only [count_tupleMs] at hc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hc
  simp only [Function.update_self, if_true] at hc
  rw [if_neg (Ne.symm h)] at hc
  have : ∑ x ∈ Finset.univ.erase i, (if ℓ' = Function.update Z i ℓ' x then 1 else 0) =
      ∑ x ∈ Finset.univ.erase i, (if ℓ' = Z x then 1 else 0) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  omega
theorem sep_of_two (𝒞 : Set (Multiset L))
    (h2 : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → 2 ≤ multisetDist C₁ C₂)
    (Z : Fin δ → L) (hZ : tupleMs Z ∈ 𝒞) (i : Fin δ) (ℓ' : L) (h : Z i ≠ ℓ') :
    tupleMs (Function.update Z i ℓ') ∉ 𝒞 := by
  intro hZ'
  have h1 := h2 _ hZ _ hZ' (ms_update_ne Z i ℓ' h)
  have h3 := dist_le_hamming Z (Function.update Z i ℓ')
  have h4 : (Finset.univ.filter fun j => Z j ≠ Function.update Z i ℓ' j).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    by_contra hab
    by_cases hai : a = i
    · subst hai
      exact hb.2 (by rw [Function.update_of_ne (Ne.symm hab)])
    · exact ha.2 (by rw [Function.update_of_ne hai])
  omega
theorem dist_ge_one (𝒞 : Set (Multiset L)) (hne : 𝒞.Nonempty)
    (hcard : ∀ C ∈ 𝒞, Multiset.card C = δ) (Z : Fin δ → L) (hZ : tupleMs Z ∉ 𝒞) :
    1 ≤ distToSet (tupleMs Z) 𝒞 := by
  unfold distToSet
  obtain ⟨C, hC, hCe⟩ := Nat.sInf_mem (hne.image (fun C₂ => multisetDist (tupleMs Z) C₂))
  rw [← hCe]
  apply one_le_dist
  · rw [card_tupleMs, hcard C hC]
  · rintro rfl; exact hZ hC
theorem dist_attained (𝒞 : Set (Multiset L)) (hne : 𝒞.Nonempty) (M : Multiset L) :
    ∃ C ∈ 𝒞, distToSet M 𝒞 = multisetDist M C := by
  obtain ⟨C, hC, hCe⟩ := Nat.sInf_mem (hne.image (fun C₂ => multisetDist M C₂))
  exact ⟨C, hC, hCe.symm⟩
end FINLib
namespace FINLib55
open AutomaticSelfReduction.Lifting FINLib
variable {L : Type*} [Fintype L] [DecidableEq L] {δ : ℕ}
theorem prod2 (i j : Fin δ) (hij : i ≠ j) (A B : Fin δ → ℝ) :
    ∏ k, (if k = i then A k else if k = j then B k else 1) = A i * B j := by
  have h : ∀ k, (if k = i then A k else if k = j then B k else 1) =
      (if k = i then A k else 1) * (if k = j then B k else 1) := by
    intro k
    by_cases h1 : k = i
    · subst h1; simp [hij]
    · simp [h1]
  rw [Finset.prod_congr rfl fun k _ => h k, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.prod_ite_eq']
  simp
theorem marg2 {p : Fin δ → L → ℝ} (hp : IsProbVectors p) (i j : Fin δ) (hij : i ≠ j) :
    ∑ Z, tupleProb p Z * (if Z i ≠ Z j then 1 else 0) = ∑ ℓ, p i ℓ * (1 - p j ℓ) := by
  let h : L → Fin δ → L → ℝ := fun ℓ k x =>
    if k = i then (if x = ℓ then 1 else 0) else if k = j then (if x = ℓ then 0 else 1) else 1
  have h1 : ∀ Z : Fin δ → L, (if Z i ≠ Z j then (1:ℝ) else 0) = ∑ ℓ, ∏ k, h ℓ k (Z k) := by
    intro Z
    have : ∀ ℓ, ∏ k, h ℓ k (Z k) = (if Z i = ℓ then 1 else 0) * (if Z j = ℓ then 0 else 1) :=
      fun ℓ => prod2 i j hij (fun k => if Z k = ℓ then 1 else 0) (fun k => if Z k = ℓ then 0 else 1)
    rw [Finset.sum_congr rfl fun ℓ _ => this ℓ]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hz : Z i = Z j
    · simp [hz]
    · simp [hz, Ne.symm hz]
  have h2 : ∀ ℓ k, ∑ x, p k x * h ℓ k x =
      (if k = i then p i ℓ else if k = j then 1 - p j ℓ else 1) := by
    intro ℓ k
    by_cases hki : k = i
    · subst hki; simp [h, mul_ite, Finset.sum_ite_eq']
    · by_cases hkj : k = j
      · subst hkj
        simp only [h, hki, if_false, if_true]
        rw [← sum_ne p hp k ℓ]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = ℓ
        · simp [hx]
        · simp [hx, Ne.symm hx]
      · simp [h, hki, hkj, hp.2 k]
  calc ∑ Z, tupleProb p Z * (if Z i ≠ Z j then 1 else 0)
      = ∑ ℓ, ∑ Z, tupleProb p Z * ∏ k, h ℓ k (Z k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [h1 Z, Finset.mul_sum]
    _ = ∑ ℓ, p i ℓ * (1 - p j ℓ) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [prod_expect, Finset.prod_congr rfl fun k _ => h2 ℓ k]
        exact prod2 i j hij (fun _ => p i ℓ) (fun _ => 1 - p j ℓ)
end FINLib55
open AutomaticSelfReduction.Lifting FINLib FINLib55 in
theorem solution {L : Type*} [Fintype L] [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ)
    (hN : P.IsNormalized) (b : ℕ) (hb : P.Dominant b)
    (p : Fin δ → L → ℝ) (hp : IsProbVectors p) :
    ∃ ℓ : L, constDisc p ℓ ≤ 2 * (nodeError p P.CB + b) + 1 := by
  have hε0 : 0 ≤ nodeError p P.CB :=
    Finset.sum_nonneg fun Z _ => mul_nonneg (tp_nonneg hp Z) (by positivity)
  have hLne : Nonempty L := by
    obtain ⟨C, hC⟩ := hN.1; obtain ⟨ℓ, _⟩ := hb.1 C hC; exact ⟨ℓ⟩
  rcases Nat.eq_zero_or_pos δ with hδ | hδ
  · subst hδ; obtain ⟨ℓ⟩ := hLne; refine ⟨ℓ, ?_⟩; simp [constDisc, disc]; positivity
  set ε := nodeError p P.CB with hε
  have hpt : ∀ Z : Fin δ → L, ∃ ℓ, ((Finset.univ.filter fun j => ¬ (ℓ = Z j)).card : ℝ) ≤
      distToSet (tupleMs Z) P.CB + b := by
    intro Z
    obtain ⟨C, hC, hd⟩ := dist_attained P.CB hN.2.1 (tupleMs Z)
    obtain ⟨ℓ, hℓ⟩ := hb.2 C hC
    refine ⟨ℓ, ?_⟩
    have h1 := natAbs_le_dist (tupleMs Z) C (by rw [card_tupleMs, P.CB_card C hC]) ℓ
    rw [← hd] at h1
    have h1' : (C.count ℓ : ℤ) - (tupleMs Z).count ℓ ≤ distToSet (tupleMs Z) P.CB := by
      have := Int.le_natAbs (a := (C.count ℓ : ℤ) - (tupleMs Z).count ℓ)
      rw [show (C.count ℓ : ℤ) - (tupleMs Z).count ℓ = -((tupleMs Z).count ℓ - C.count ℓ) by ring,
        Int.natAbs_neg] at this
      rw [show (C.count ℓ : ℤ) - (tupleMs Z).count ℓ = -((tupleMs Z).count ℓ - C.count ℓ) by ring]
      omega
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => ℓ = Z j)
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    have h4 : (tupleMs Z).count ℓ = (Finset.univ.filter fun j => ℓ = Z j).card := by
      rw [count_tupleMs, Finset.card_filter]
    have : (Finset.univ.filter fun j => ¬ (ℓ = Z j)).card ≤ distToSet (tupleMs Z) P.CB + b := by
      omega
    exact_mod_cast this
  let Npairs : (Fin δ → L) → ℝ := fun Z => ∑ i, ∑ j, if Z i ≠ Z j then 1 else 0
  have hN1 : ∀ Z, Npairs Z ≤ 2 * δ * (distToSet (tupleMs Z) P.CB + b) := by
    intro Z
    obtain ⟨ℓ, hℓ⟩ := hpt Z
    set k : ℝ := ∑ j, (if ¬ (ℓ = Z j) then (1:ℝ) else 0) with hk
    have hk' : k = ((Finset.univ.filter fun j => ¬ (ℓ = Z j)).card : ℝ) := by
      rw [hk, Finset.card_filter]; push_cast; rfl
    have : Npairs Z ≤ ∑ i : Fin δ, ∑ j : Fin δ,
        ((if ¬ (ℓ = Z i) then (1:ℝ) else 0) + (if ¬ (ℓ = Z j) then (1:ℝ) else 0)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : Z i = Z j
      · rw [if_neg (not_not.2 hij)]; split_ifs <;> norm_num
      · rw [if_pos hij]
        by_cases hi : ℓ = Z i
        · have hj : ¬ ℓ = Z j := fun h => hij (hi ▸ h)
          rw [if_neg (not_not.2 hi), if_pos hj]; norm_num
        · rw [if_pos hi]; split_ifs <;> norm_num
    have hsum : ∑ i : Fin δ, ∑ j : Fin δ,
        ((if ¬ (ℓ = Z i) then (1:ℝ) else 0) + (if ¬ (ℓ = Z j) then (1:ℝ) else 0)) = 2 * δ * k := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      rw [hk]; ring
    rw [hk'] at hsum
    have hδ0 : (0:ℝ) ≤ 2 * δ := by positivity
    nlinarith
  have hEup : ∑ Z, tupleProb p Z * Npairs Z ≤ 2 * δ * (ε + b) := by
    calc ∑ Z, tupleProb p Z * Npairs Z
        ≤ ∑ Z, tupleProb p Z * (2 * δ * (distToSet (tupleMs Z) P.CB + b)) :=
          Finset.sum_le_sum fun Z _ => mul_le_mul_of_nonneg_left (hN1 Z) (tp_nonneg hp Z)
      _ = 2 * δ * (ε + b * ∑ Z, tupleProb p Z) := by
          rw [hε]; unfold nodeError
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z _ => ?_; ring
      _ = 2 * δ * (ε + b) := by rw [sum_tp hp, mul_one]
  let c : Fin δ → L → ℝ := fun i ℓ => ∑ j, if j = i then 0 else 1 - p j ℓ
  have hEeq : ∑ Z, tupleProb p Z * Npairs Z = ∑ i, ∑ ℓ, p i ℓ * c i ℓ := by
    calc ∑ Z, tupleProb p Z * Npairs Z
        = ∑ i, ∑ j, ∑ Z, tupleProb p Z * (if Z i ≠ Z j then 1 else 0) := by
          simp only [Npairs, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, (if j = i then 0 else ∑ ℓ, p i ℓ * (1 - p j ℓ)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp
          · rw [if_neg hji, marg2 hp i j (Ne.symm hji)]
      _ = ∑ i, ∑ ℓ, p i ℓ * c i ℓ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [c, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin δ)),
      ∑ ℓ, p i ℓ * c i ℓ ≤ 2 * (ε + b) := by
    apply Finset.exists_le_of_sum_le (Finset.univ_nonempty_iff.2 ⟨⟨0, hδ⟩⟩)
    rw [← hEeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  set s := Finset.univ.filter fun ℓ => 0 < p i ℓ with hs
  have hsne : s.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have : ∑ ℓ, p i ℓ ≤ 0 := Finset.sum_nonpos fun ℓ _ => by
      by_contra h; push Not at h
      have : ℓ ∈ s := by simp [hs, h]
      rw [hcon] at this; simp at this
    rw [hp.2 i] at this; norm_num at this
  have hsum_s : ∑ ℓ ∈ s, p i ℓ * c i ℓ = ∑ ℓ, p i ℓ * c i ℓ := by
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs with h
    · rfl
    · have : p i ℓ = 0 := le_antisymm (not_lt.1 h) (hp.1 i ℓ)
      simp [this]
  have hsum_s2 : ∑ ℓ ∈ s, p i ℓ * (2 * (ε + b)) = 2 * (ε + b) := by
    rw [← Finset.sum_mul]
    have : ∑ ℓ ∈ s, p i ℓ = ∑ ℓ, p i ℓ := by
      rw [hs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      split_ifs with h
      · rfl
      · exact (le_antisymm (not_lt.1 h) (hp.1 i ℓ)).symm
    rw [this, hp.2 i, one_mul]
  obtain ⟨ℓ, hℓs, hℓ⟩ := Finset.exists_le_of_sum_le (f := fun ℓ => p i ℓ * c i ℓ)
    (g := fun ℓ => p i ℓ * (2 * (ε + b))) hsne (by rw [hsum_s, hsum_s2]; exact hi)
  have hpos : 0 < p i ℓ := by simpa [hs] using hℓs
  have hc : c i ℓ ≤ 2 * (ε + b) := le_of_mul_le_mul_left hℓ hpos
  refine ⟨ℓ, ?_⟩
  have hcD : constDisc p ℓ = c i ℓ + (1 - p i ℓ) := by
    unfold constDisc disc
    simp only [c]
    have : ∀ j : Fin δ, (1 - p j ℓ) = (if j = i then 0 else 1 - p j ℓ) +
        (if j = i then 1 - p j ℓ else 0) := by
      intro j; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hcD]
  linarith [hp.1 i ℓ]
