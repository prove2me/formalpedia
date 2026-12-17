-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:12:59.43369+00:00
-- url     : https://prove2.me/submissions/ffe361f6-3a88-450f-8762-ea720310125e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix

namespace CarbonPricingTraffic

open Matrix

namespace T31

open Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {N : Inst} {J : Type} [Fintype J]

/-- Row index of the LP: nonnegativity rows, demand rows (≤ and ≥), externality rows. -/
abbrev Row (N : Inst) (J : Type) := N.Path ⊕ (N.I ⊕ (N.I ⊕ J))

noncomputable def A (g : J → N.Flow → N.Flow) (u : N.Flow) : Matrix (Row N J) N.Path ℝ :=
  fun r k => match r with
  | Sum.inl ip => if k = ip then -1 else 0
  | Sum.inr (Sum.inl i) => if k.1 = i then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl i)) => if k.1 = i then -1 else 0
  | Sum.inr (Sum.inr (Sum.inr j)) => g j u k

noncomputable def b (g : J → N.Flow → N.Flow) (u : N.Flow) : Row N J → ℝ :=
  fun r => match r with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => N.d i
  | Sum.inr (Sum.inr (Sum.inl i)) => -N.d i
  | Sum.inr (Sum.inr (Sum.inr j)) => Inst.totalExt g j u

lemma sum_fiber (x : N.Flow) (i : N.I) :
    ∑ k : N.Path, (if k.1 = i then x k else 0) = ∑ p : N.P i, x ⟨i, p⟩ := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · simp

lemma mulVec_inl (g : J → N.Flow → N.Flow) (u x : N.Flow) (ip : N.Path) :
    (A g u *ᵥ x) (Sum.inl ip) = - x ip := by
  classical
  simp [Matrix.mulVec, dotProduct, A]

lemma mulVec_dem (g : J → N.Flow → N.Flow) (u x : N.Flow) (i : N.I) :
    (A g u *ᵥ x) (Sum.inr (Sum.inl i)) = ∑ p : N.P i, x ⟨i, p⟩ := by
  classical
  rw [← sum_fiber]
  simp only [Matrix.mulVec, dotProduct, A]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma mulVec_dem' (g : J → N.Flow → N.Flow) (u x : N.Flow) (i : N.I) :
    (A g u *ᵥ x) (Sum.inr (Sum.inr (Sum.inl i))) = - ∑ p : N.P i, x ⟨i, p⟩ := by
  classical
  rw [← sum_fiber, ← Finset.sum_neg_distrib]
  simp only [Matrix.mulVec, dotProduct, A]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma mulVec_ext (g : J → N.Flow → N.Flow) (u x : N.Flow) (j : J) :
    (A g u *ᵥ x) (Sum.inr (Sum.inr (Sum.inr j))) = ∑ ip, g j u ip * x ip := by
  simp [Matrix.mulVec, dotProduct, A]

lemma tmulVec (g : J → N.Flow → N.Flow) (u : N.Flow) (y : Row N J → ℝ) (k : N.Path) :
    ((A g u)ᵀ *ᵥ y) k = - y (Sum.inl k) + y (Sum.inr (Sum.inl k.1))
      - y (Sum.inr (Sum.inr (Sum.inl k.1))) + ∑ j, g j u k * y (Sum.inr (Sum.inr (Sum.inr j))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, A]
  have h1 : ∑ x : N.Path, (if k = x then (-1 : ℝ) else 0) * y (Sum.inl x) = - y (Sum.inl k) := by
    simp [ite_mul, Finset.sum_ite_eq]
  have h2 : ∑ x : N.I, (if k.1 = x then (1 : ℝ) else 0) * y (Sum.inr (Sum.inl x)) =
      y (Sum.inr (Sum.inl k.1)) := by
    simp [ite_mul, Finset.sum_ite_eq]
  have h3 : ∑ x : N.I, (if k.1 = x then (-1 : ℝ) else 0) * y (Sum.inr (Sum.inr (Sum.inl x))) =
      - y (Sum.inr (Sum.inr (Sum.inl k.1))) := by
    simp [ite_mul, Finset.sum_ite_eq]
  rw [h1, h2, h3]; ring

lemma feas_iff (g : J → N.Flow → N.Flow) (u x : N.Flow) :
    A g u *ᵥ x ≤ b g u ↔ x ∈ N.feasible ∧ ∀ j, ∑ ip, g j u ip * x ip ≤ Inst.totalExt g j u := by
  constructor
  · intro h
    refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun j => ?_⟩
    · have := h (Sum.inl ip); rw [mulVec_inl] at this; simp [b] at this; linarith
    · have h1 := h (Sum.inr (Sum.inl i)); have h2 := h (Sum.inr (Sum.inr (Sum.inl i)))
      rw [mulVec_dem] at h1; rw [mulVec_dem'] at h2; simp only [b] at h1 h2; linarith
    · have := h (Sum.inr (Sum.inr (Sum.inr j))); rw [mulVec_ext] at this; simpa [b] using this
  · rintro ⟨⟨hx0, hxd⟩, hj⟩ r
    rcases r with ip | i | i | j
    · rw [mulVec_inl]; simp [b, hx0 ip]
    · rw [mulVec_dem]; simp [b, hxd i]
    · rw [mulVec_dem']; simp [b, hxd i]
    · rw [mulVec_ext]; simpa [b] using hj j

end T31

end CarbonPricingTraffic

open CarbonPricingTraffic CarbonPricingTraffic.T31 Matrix in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (g : J → N.Flow → N.Flow) (u : N.Flow) (hu : u ∈ N.feasible) :
    N.FlowImplementable τ g u ↔ N.SolvesLP1 τ g u := by
  classical
  constructor
  · -- implementable ⇒ optimal for (1)
    rintro ⟨price, hprice, hWE⟩
    refine ⟨hu, fun x hx hxj => ?_⟩
    set c := Inst.pricedCost τ g price u with hc
    -- the per-commodity minimum cost
    let μ : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
    have hμle : ∀ ip : N.Path, μ ip.1 ≤ c ip := fun ip =>
      Finset.inf'_le (fun p : N.P ip.1 => c ⟨ip.1, p⟩) (Finset.mem_univ ip.2)
    have hμeq : ∀ ip : N.Path, c ip * u ip = μ ip.1 * u ip := by
      intro ⟨i, p⟩
      rcases (hu.1 ⟨i, p⟩).lt_or_eq with h | h
      · have : c ⟨i, p⟩ ≤ μ i := Finset.le_inf' _ _ (fun q _ => hWE.2 i p q h)
        have := hμle ⟨i, p⟩
        have : c ⟨i, p⟩ = μ i := le_antisymm (by assumption) this
        rw [this]
      · rw [← h]; simp
    have hsum : ∀ z : N.Flow, z ∈ N.feasible → ∑ ip, μ ip.1 * z ip = ∑ i, μ i * N.d i := by
      intro z hz
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hz.2 i, Finset.mul_sum]
    have hcu : ∑ ip, c ip * u ip = ∑ i, μ i * N.d i := by
      rw [← hsum u hu]; exact Finset.sum_congr rfl fun ip _ => hμeq ip
    have hcx : ∑ i, μ i * N.d i ≤ ∑ ip, c ip * x ip := by
      rw [← hsum x hx]
      exact Finset.sum_le_sum fun ip _ => mul_le_mul_of_nonneg_right (hμle ip) (hx.1 ip)
    -- expand c = τ + ∑ λ g
    have hexp : ∀ z : N.Flow, ∑ ip, c ip * z ip =
        ∑ ip, τ u ip * z ip + ∑ j, price j * ∑ ip, g j u ip * z ip := by
      intro z
      simp only [hc, Inst.pricedCost, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring
    have hlam : ∑ j, price j * ∑ ip, g j u ip * x ip ≤
        ∑ j, price j * ∑ ip, g j u ip * u ip :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxj j) (hprice j)
    have e1 := hexp u
    have e2 := hexp x
    linarith
  · -- optimal for (1) ⇒ implementable, by LP duality
    rintro ⟨-, hopt⟩
    have hP : ∃ x, A g u *ᵥ x ≤ b g u :=
      ⟨u, (feas_iff g u u).2 ⟨hu, fun j => le_of_eq rfl⟩⟩
    -- a dual feasible point
    let M : N.I → ℝ := fun i => ∑ p : N.P i, |τ u ⟨i, p⟩|
    let y0 : Row N J → ℝ := fun r => match r with
      | Sum.inl ip => τ u ip + M ip.1
      | Sum.inr (Sum.inl i) => M i
      | Sum.inr (Sum.inr (Sum.inl i)) => 0
      | Sum.inr (Sum.inr (Sum.inr _)) => 0
    have hD : ∃ y, 0 ≤ y ∧ (A g u)ᵀ *ᵥ y = -τ u := by
      refine ⟨y0, fun r => ?_, funext fun k => ?_⟩
      · rcases r with ip | i | i | j
        · show 0 ≤ τ u ip + M ip.1
          have : |τ u ip| ≤ M ip.1 := by
            obtain ⟨i, p⟩ := ip
            exact Finset.single_le_sum (f := fun p : N.P i => |τ u ⟨i, p⟩|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
          linarith [neg_abs_le (τ u ip)]
        · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        · exact le_refl _
        · exact le_refl _
      · rw [tmulVec]; simp [y0]
    obtain ⟨xs, y, hxs, hy0, hAy, hval, hmax⟩ := LP.strong_duality_matrix (A g u) (b g u) (-τ u) hP hD
    have hu' : A g u *ᵥ u ≤ b g u := (feas_iff g u u).2 ⟨hu, fun j => le_of_eq rfl⟩
    have h1 := hmax u hu'
    obtain ⟨hxsF, hxsj⟩ := (feas_iff g u xs).1 hxs
    have h2 := hopt xs hxsF hxsj
    -- so (-τ u) ⬝ᵥ u = b ⬝ᵥ y
    have hcu : (-τ u) ⬝ᵥ u = b g u ⬝ᵥ y := by
      have : (-τ u) ⬝ᵥ xs ≤ (-τ u) ⬝ᵥ u := by
        simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; linarith
      linarith
    -- complementary slackness: y ⬝ᵥ (b - A u) = 0
    have hyAu : y ⬝ᵥ (A g u *ᵥ u) = (-τ u) ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAy]
    have hcs : y ⬝ᵥ (b g u - A g u *ᵥ u) = 0 := by
      rw [dotProduct_sub, hyAu, dotProduct_comm y (b g u), ← hcu, sub_self]
    have hcs' : ∑ ip, y (Sum.inl ip) * u ip = 0 := by
      rw [← hcs]
      simp only [dotProduct, Fintype.sum_sum_type, Pi.sub_apply, mulVec_inl, mulVec_dem,
        mulVec_dem', mulVec_ext, b, hu.2]
      simp [Inst.totalExt]
    have hzero : ∀ ip, y (Sum.inl ip) * u ip = 0 :=
      fun ip => (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (hy0 (Sum.inl k)) (hu.1 k))).1 hcs' ip (Finset.mem_univ _)
    have hcost : ∀ k : N.Path, Inst.pricedCost τ g (fun j => y (Sum.inr (Sum.inr (Sum.inr j)))) u k
        = y (Sum.inl k) - y (Sum.inr (Sum.inl k.1)) + y (Sum.inr (Sum.inr (Sum.inl k.1))) := by
      intro k
      have := congrFun hAy k
      rw [tmulVec] at this
      simp only [Inst.pricedCost, Pi.neg_apply] at this ⊢
      have e : ∑ j, y (Sum.inr (Sum.inr (Sum.inr j))) * g j u k =
          ∑ j, g j u k * y (Sum.inr (Sum.inr (Sum.inr j))) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [e]; linarith
    refine ⟨fun j => y (Sum.inr (Sum.inr (Sum.inr j))), fun j => hy0 _, hu, fun i p q hp => ?_⟩
    have hy : y (Sum.inl ⟨i, p⟩) = 0 := by
      have := hzero ⟨i, p⟩
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hp.ne'
    rw [hcost, hcost, hy]
    have := hy0 (Sum.inl ⟨i, q⟩)
    simp only [Pi.zero_apply] at this
    linarith
