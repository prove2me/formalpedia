-- Prove2me | solution 1 for LowRankMisspec.RankOne.proposition_A_7
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T08:43:13.832603+00:00
-- url     : https://prove2.me/submissions/4eed759f-7cf0-4f43-ba17-0d7b5a846feb

import Mathlib
import Definitions.hex_b5.hex_86.Def_LowRankMisspec_RankOne_Laws
import Definitions.hex_e8.hex_c6.Def_LowRankMisspec_RankOne_Rank

namespace LRMAux
open LowRankMisspec.RankOne

/-- mix the first `t` coordinates of `x` with the remaining ones of `y`. -/
def mix {σ T : ℕ} (t : ℕ) (x y : Str σ T) : Str σ T :=
  fun i => if (i : ℕ) < t then x i else y i

def res {σ T : ℕ} (t : ℕ) (ht : t ≤ T) (x : Str σ T) : Fin t → Fin σ :=
  fun i => x ⟨i, lt_of_lt_of_le i.2 ht⟩

def shift {σ T : ℕ} (t : ℕ) (ht : t ≤ T) (y : Str σ T) : Fin (T - t) → Fin σ :=
  fun i => y ⟨t + i, by have := i.2; omega⟩

lemma catStr_res_shift {σ T : ℕ} (t : ℕ) (ht : t ≤ T) (x y : Str σ T) :
    catStr (res t ht x) (shift t ht y) = mix t x y := by
  funext i
  unfold catStr mix res shift
  by_cases hi : (i : ℕ) < t
  · rw [dif_pos hi, if_pos hi]
  · rw [dif_neg hi, if_neg hi]
    congr 1
    apply Fin.ext
    show t + ((i : ℕ) - t) = (i : ℕ)
    omega

lemma rank_one_factor {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (h : M.rank ≤ 1) :
    ∃ (v : m → ℝ) (c : n → ℝ), ∀ i j, M i j = c j * v i := by
  unfold Matrix.rank at h
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h
  have hc : ∀ j : n, ∃ c : ℝ, c • (v : m → ℝ) = M.mulVec (Pi.single j 1) := by
    intro j
    obtain ⟨c, hc⟩ := hv ⟨M.mulVec (Pi.single j 1), LinearMap.mem_range.mpr ⟨Pi.single j 1, rfl⟩⟩
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  choose c hc using hc
  refine ⟨(v : m → ℝ), c, fun i j => ?_⟩
  have h1 := congrFun (hc j) i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one] at h1
  first
    | exact h1.symm
    | simpa using h1.symm

lemma minor {σ T : ℕ} (P : Str σ T → ℝ) (t : ℕ) (ht : t ≤ T)
    (hr : (jointMatrix P t).rank ≤ 1) (x y x' y' : Str σ T) :
    P (mix t x y) * P (mix t x' y') = P (mix t x y') * P (mix t x' y) := by
  classical
  obtain ⟨v, c, hvc⟩ := rank_one_factor (jointMatrix P t) hr
  have key : ∀ a b : Str σ T, P (mix t a b) = c (res t ht a) * v (shift t ht b) := by
    intro a b
    rw [← catStr_res_shift t ht a b]
    exact hvc (shift t ht b) (res t ht a)
  rw [key, key, key, key]
  ring

lemma step {σ T : ℕ} (P : Str σ T → ℝ) (hsum : ∑ z, P z = 1) (t : ℕ) (ht : t < T)
    (hm : ∀ x y x' y' : Str σ T,
      P (mix t x y) * P (mix t x' y') = P (mix t x y') * P (mix t x' y))
    (x : Str σ T) :
    ∑ z ∈ Finset.univ.filter (fun z : Str σ T => ∀ i : Fin T, (i : ℕ) < t + 1 → z i = x i), P z =
      (∑ z ∈ Finset.univ.filter (fun z : Str σ T => ∀ i : Fin T, (i : ℕ) < t → z i = x i), P z) *
        marginal P ⟨t, ht⟩ (x ⟨t, ht⟩) := by
  classical
  have hmarg : marginal P ⟨t, ht⟩ (x ⟨t, ht⟩) =
      ∑ z ∈ Finset.univ.filter (fun z : Str σ T => z ⟨t, ht⟩ = x ⟨t, ht⟩), P z := by
    unfold marginal
    rw [Finset.sum_filter]
  rw [hmarg, Finset.sum_mul_sum, ← Finset.sum_product']
  have e1 : ∑ z ∈ Finset.univ.filter (fun z : Str σ T => ∀ i : Fin T, (i : ℕ) < t + 1 → z i = x i),
      P z = ∑ p ∈ (Finset.univ.filter
        (fun z : Str σ T => ∀ i : Fin T, (i : ℕ) < t + 1 → z i = x i)) ×ˢ
          (Finset.univ : Finset (Str σ T)), P p.1 * P p.2 := by
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, hsum, mul_one]
  rw [e1]
  apply Finset.sum_nbij' (fun p => (mix t x p.2, mix t p.2 p.1))
    (fun q => (mix t x q.2, mix t q.2 q.1))
  · rintro ⟨z, w⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp ⊢
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [mix, if_pos hi]
    · have hz := hp ⟨t, ht⟩ (by simp)
      simp only [mix, lt_irrefl, if_false]
      exact hz
  · rintro ⟨u, u'⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq ⊢
    intro i hi
    by_cases h1 : (i : ℕ) < t
    · simp only [mix, if_pos h1]
    · have hit : i = ⟨t, ht⟩ := Fin.ext (by simp only; omega)
      simp only [mix, if_neg h1]
      rw [hit]
      exact hq.2
  · rintro ⟨z, w⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
    apply Prod.ext
    · funext i
      by_cases h1 : (i : ℕ) < t
      · simp only [mix, if_pos h1]
        exact (hp i (by omega)).symm
      · simp only [mix, if_neg h1]
    · funext i
      by_cases h1 : (i : ℕ) < t
      · simp only [mix, if_pos h1]
      · simp only [mix, if_neg h1]
  · rintro ⟨u, u'⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    apply Prod.ext
    · funext i
      by_cases h1 : (i : ℕ) < t
      · simp only [mix, if_pos h1]
        exact (hq.1 i h1).symm
      · simp only [mix, if_neg h1]
    · funext i
      by_cases h1 : (i : ℕ) < t
      · simp only [mix, if_pos h1]
      · simp only [mix, if_neg h1]
  · rintro ⟨z, w⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
    have hz : z = mix t x z := by
      funext i
      by_cases h1 : (i : ℕ) < t
      · simp only [mix, if_pos h1]
        exact hp i (by omega)
      · simp only [mix, if_neg h1]
    have hw : w = mix t w w := by
      funext i
      simp only [mix, ite_self]
    show P z * P w = P (mix t x w) * P (mix t w z)
    calc P z * P w = P (mix t x z) * P (mix t w w) := by rw [← hz, ← hw]
      _ = P (mix t x w) * P (mix t w z) := hm x z w w

lemma forward {σ T : ℕ} (P : Str σ T → ℝ) (hsum : ∑ z, P z = 1)
    (hr : ∀ t ≤ T, (jointMatrix P t).rank ≤ 1) : IsProductDist P := by
  classical
  intro x
  have hpre : ∀ t : ℕ, t ≤ T →
      ∑ z ∈ Finset.univ.filter (fun z : Str σ T => ∀ i : Fin T, (i : ℕ) < t → z i = x i), P z =
        ∏ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < t), marginal P j (x j) := by
    intro t
    induction t with
    | zero =>
      intro _
      have e1 : Finset.univ.filter (fun z : Str σ T => ∀ i : Fin T, (i : ℕ) < 0 → z i = x i) =
          Finset.univ := by
        ext z
        simp
      have e2 : Finset.univ.filter (fun j : Fin T => (j : ℕ) < 0) = ∅ := by
        ext j
        simp
      rw [e1, e2, Finset.prod_empty, hsum]
    | succ t ih =>
      intro ht
      have ht' : t < T := by omega
      rw [step P hsum t ht' (minor P t (by omega) (hr t (by omega))) x, ih (by omega)]
      have e2 : Finset.univ.filter (fun j : Fin T => (j : ℕ) < t + 1) =
          insert (⟨t, ht'⟩ : Fin T) (Finset.univ.filter (fun j : Fin T => (j : ℕ) < t)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [e2, Finset.prod_insert (by simp), mul_comm]
  have h := hpre T le_rfl
  have e1 : Finset.univ.filter (fun z : Str σ T => ∀ i : Fin T, (i : ℕ) < T → z i = x i) = {x} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hz
      funext i
      exact hz i i.2
    · rintro rfl i _
      rfl
  have e2 : Finset.univ.filter (fun j : Fin T => (j : ℕ) < T) = Finset.univ := by
    ext j
    simp
  rw [e1, e2, Finset.sum_singleton] at h
  exact h

lemma rank_le_of_prod {σ T : ℕ} (P : Str σ T → ℝ) (hprod : IsProductDist P) (t : ℕ) :
    (jointMatrix P t).rank ≤ 1 := by
  classical
  have e : jointMatrix P t = Matrix.vecMulVec
      (fun f : Fin (T - t) → Fin σ => ∏ j ∈ Finset.univ.filter (fun j : Fin T => ¬ (j : ℕ) < t),
        (if hj : (j : ℕ) < t then (1 : ℝ)
          else marginal P j (f ⟨(j : ℕ) - t, by have := j.2; omega⟩)))
      (fun h : Fin t → Fin σ => ∏ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < t),
        (if hj : (j : ℕ) < t then marginal P j (h ⟨(j : ℕ), hj⟩) else (1 : ℝ))) := by
    ext f h
    rw [Matrix.vecMulVec_apply]
    show P (catStr h f) = _
    rw [hprod (catStr h f), ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin T => (j : ℕ) < t), mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      have hj' : ¬ (j : ℕ) < t := (Finset.mem_filter.mp hj).2
      simp only [catStr, dif_neg hj']
    · apply Finset.prod_congr rfl
      intro j hj
      have hj' : (j : ℕ) < t := (Finset.mem_filter.mp hj).2
      simp only [catStr, dif_pos hj']
  rw [e]
  exact Matrix.rank_vecMulVec_le _ _

lemma rank_pos_zero {σ T : ℕ} (P : Str σ T → ℝ) (hsum : ∑ z, P z = 1) :
    1 ≤ (jointMatrix P 0).rank := by
  classical
  by_contra hlt
  have h0 : (jointMatrix P 0).rank = 0 := by omega
  have hz : ∀ x : Str σ T, P x = 0 := by
    intro x
    have hM : ∀ i j, jointMatrix P 0 i j = 0 := by
      intro i j
      have hb : LinearMap.range (jointMatrix P 0).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hm : (jointMatrix P 0).mulVec (Pi.single j 1) ∈
          LinearMap.range (jointMatrix P 0).mulVecLin := LinearMap.mem_range.mpr ⟨_, rfl⟩
      rw [hb, Submodule.mem_bot] at hm
      have h9 := congrFun hm i
      simpa [Matrix.mulVec_single_one] using h9
    have h1 : (jointMatrix P 0) (shift 0 (Nat.zero_le T) x) (res 0 (Nat.zero_le T) x) = 0 :=
      hM _ _
    have h2 : (jointMatrix P 0) (shift 0 (Nat.zero_le T) x) (res 0 (Nat.zero_le T) x) =
        P (mix 0 x x) := by
      show P (catStr _ _) = _
      rw [catStr_res_shift]
    have h3 : mix 0 x x = x := by
      funext i
      simp only [mix, ite_self]
    rw [h2, h3] at h1
    exact h1
  rw [Finset.sum_congr rfl (fun z _ => hz z), Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum

end LRMAux

open LowRankMisspec.RankOne

theorem solution {σ T : ℕ} (P : Str σ T → ℝ) (hP : IsLaw P) :
    drank P = 1 ↔ IsProductDist P := by
  constructor
  · intro h
    apply LRMAux.forward P hP.2
    intro t ht
    have h1 : (jointMatrix P t).rank ≤ drank P :=
      Finset.le_sup (f := fun t => (jointMatrix P t).rank) (Finset.mem_range.mpr (by omega))
    omega
  · intro h
    apply le_antisymm
    · apply Finset.sup_le
      intro t _
      exact LRMAux.rank_le_of_prod P h t
    · have h1 : (jointMatrix P 0).rank ≤ drank P :=
        Finset.le_sup (f := fun t => (jointMatrix P t).rank) (Finset.mem_range.mpr (by omega))
      exact le_trans (LRMAux.rank_pos_zero P hP.2) h1
