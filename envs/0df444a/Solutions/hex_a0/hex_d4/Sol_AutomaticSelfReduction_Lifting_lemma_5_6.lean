-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:55:13.875646+00:00
-- url     : https://prove2.me/submissions/4d6ba664-3181-43a3-a506-e96375e6e1b7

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
open AutomaticSelfReduction.Lifting FINLib in
theorem solution {L : Type*} [Fintype L] [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ)
    (hN : P.IsNormalized) (h2 : P.TwoSeparated) (b : ℕ) (ℓ : L)
    (p : Fin δ → L → ℝ) (hp : IsProbVectors p)
    (hq : restrictedFailure p P.CB b ℓ < 1) :
    restrictedMinDisc p P.CB b ℓ ≤
      (constDisc p ℓ + b + 1) * restrictedFailure p P.CB b ℓ /
        (1 - restrictedFailure p P.CB b ℓ) := by
  set V := dominatedTuples P.CB b ℓ with hV
  have hsep : ∀ Z ∈ V, ∀ i ℓ', Z i ≠ ℓ' → Function.update Z i ℓ' ∉ V :=
    fun Z hZ i ℓ' h hZ' => sep_of_two P.CB h2.2 Z hZ.1 i ℓ' h hZ'.1
  have hqdef : restrictedFailure p P.CB b ℓ = ∑ Z, (if Z ∉ V then tupleProb p Z else 0) := by
    unfold restrictedFailure; rw [Finset.sum_filter]
  have hmle : ∀ C ∈ V, restrictedMinDisc p P.CB b ℓ ≤ disc p C := fun C hC =>
    ciInf_le (Set.finite_range _).bddBelow (⟨C, hC⟩ : V)
  have hlow := lower hp V _ hmle
  rw [split_one hp V, ← hqdef] at hlow
  have hD0 : 0 ≤ constDisc p ℓ := by
    unfold constDisc disc
    exact Finset.sum_nonneg fun i _ => by linarith [p_le_one hp i ℓ]
  have hdiscD : ∀ Z : Fin δ → L,
      disc p Z ≤ constDisc p ℓ + ((Finset.univ.filter fun j => ¬ (ℓ = Z j)).card : ℝ) := by
    intro Z; unfold constDisc disc
    rw [Finset.card_filter]; push_cast; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h : ℓ = Z j
    · simp [h]
    · simp only [h, not_false_eq_true, if_true]; linarith [hp.1 j (Z j), p_le_one hp j ℓ]
  have hkV : ∀ C ∈ V, (Finset.univ.filter fun j => ¬ (ℓ = C j)).card ≤ b := by
    intro C hC
    have h1 := hC.2
    rw [count_tupleMs, ← Finset.card_filter] at h1
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => ℓ = C j)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hkupd : ∀ Z i ℓ', Function.update Z i ℓ' ∈ V →
      (Finset.univ.filter fun j => ¬ (ℓ = Z j)).card ≤ b + 1 := by
    intro Z i ℓ' hZ'
    have h1 := hkV _ hZ'
    have hsub : (Finset.univ.filter fun j => ¬ (ℓ = Z j)) ⊆
        insert i (Finset.univ.filter fun j => ¬ (ℓ = Function.update Z i ℓ' j)) := by
      intro j hj
      by_cases hji : j = i
      · simp [hji]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [Function.update_of_ne hji, hj]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  have hW : ∀ Z, Z ∉ V → W p V Z ≤ constDisc p ℓ + b + 1 := by
    intro Z hZ
    by_cases hW0 : W p V Z = 0
    · rw [hW0]; positivity
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW0
      obtain ⟨ℓ', -, hℓ'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      have hc : Function.update Z i ℓ' ∈ V ∧ Z i ≠ ℓ' := by
        by_contra hc; exact hℓ' (if_neg hc)
      have hk := hkupd Z i ℓ' hc.1
      have hk' : ((Finset.univ.filter fun j => ¬ (ℓ = Z j)).card : ℝ) ≤ b + 1 := by exact_mod_cast hk
      linarith [W_le_disc hp V Z, hdiscD Z]
  have hup : ∑ Z, tupleProb p Z * W p V Z ≤ (constDisc p ℓ + b + 1) * restrictedFailure p P.CB b ℓ := by
    rw [hqdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun Z _ => ?_
    by_cases hZ : Z ∈ V
    · simp [hZ, W_zero V hsep Z hZ]
    · simp only [hZ, not_false_eq_true, if_true]
      rw [mul_comm (constDisc p ℓ + b + 1)]
      exact mul_le_mul_of_nonneg_left (hW Z hZ) (tp_nonneg hp Z)
  rw [le_div_iff₀ (by linarith)]
  linarith
