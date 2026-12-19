-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_capped_prices_implementable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:03:27.468888+00:00
-- url     : https://prove2.me/submissions/cf2c5f79-2042-4f5d-8252-012f441593b6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix

namespace CarbonPricingTraffic

open Matrix

namespace TCap

open Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {N : Inst} {J : Type} [Fintype J]

/-- variables: path flows and slacks -/
abbrev Var (N : Inst) (J : Type) := N.Path ⊕ J
/-- rows: x ≥ 0, s ≥ 0, demand ≤, demand ≥, relaxed externality rows -/
abbrev Row (N : Inst) (J : Type) := N.Path ⊕ (J ⊕ (N.I ⊕ (N.I ⊕ J)))

noncomputable def A (g : J → N.Flow → N.Flow) (u : N.Flow) : Matrix (Row N J) (Var N J) ℝ :=
  fun r v => match r, v with
  | Sum.inl ip, Sum.inl k => if k = ip then -1 else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (Sum.inl _), Sum.inl _ => 0
  | Sum.inr (Sum.inl j), Sum.inr j' => if j' = j then -1 else 0
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl k => if k.1 = i then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), Sum.inl k => if k.1 = i then -1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), Sum.inr _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))), Sum.inl k => g j u k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))), Sum.inr j' => if j' = j then -1 else 0

noncomputable def b (g : J → N.Flow → N.Flow) (u : N.Flow) : Row N J → ℝ :=
  fun r => match r with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl i)) => N.d i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => -N.d i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => Inst.totalExt g j u

/-- the pair `(x, s)` as a vector -/
def pack (x : N.Flow) (s : J → ℝ) : Var N J → ℝ := Sum.elim x s

lemma sum_fiber (x : N.Flow) (i : N.I) :
    ∑ k : N.Path, (if k.1 = i then x k else 0) = ∑ p : N.P i, x ⟨i, p⟩ := by
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · simp

lemma mv_x (g : J → N.Flow → N.Flow) (u x : N.Flow) (s : J → ℝ) (ip : N.Path) :
    (A g u *ᵥ pack x s) (Sum.inl ip) = - x ip := by
  simp [Matrix.mulVec, dotProduct, A, pack, Fintype.sum_sum_type]

lemma mv_s (g : J → N.Flow → N.Flow) (u x : N.Flow) (s : J → ℝ) (j : J) :
    (A g u *ᵥ pack x s) (Sum.inr (Sum.inl j)) = - s j := by
  simp [Matrix.mulVec, dotProduct, A, pack, Fintype.sum_sum_type]

lemma mv_dem (g : J → N.Flow → N.Flow) (u x : N.Flow) (s : J → ℝ) (i : N.I) :
    (A g u *ᵥ pack x s) (Sum.inr (Sum.inr (Sum.inl i))) = ∑ p : N.P i, x ⟨i, p⟩ := by
  rw [← sum_fiber]
  simp only [Matrix.mulVec, dotProduct, A, pack, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma mv_dem' (g : J → N.Flow → N.Flow) (u x : N.Flow) (s : J → ℝ) (i : N.I) :
    (A g u *ᵥ pack x s) (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) = - ∑ p : N.P i, x ⟨i, p⟩ := by
  rw [← sum_fiber, ← Finset.sum_neg_distrib]
  simp only [Matrix.mulVec, dotProduct, A, pack, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma mv_ext (g : J → N.Flow → N.Flow) (u x : N.Flow) (s : J → ℝ) (j : J) :
    (A g u *ᵥ pack x s) (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) =
      ∑ ip, g j u ip * x ip - s j := by
  simp [Matrix.mulVec, dotProduct, A, pack, Fintype.sum_sum_type, ite_mul, sub_eq_add_neg]

lemma tmv_x (g : J → N.Flow → N.Flow) (u : N.Flow) (y : Row N J → ℝ) (k : N.Path) :
    ((A g u)ᵀ *ᵥ y) (Sum.inl k) = - y (Sum.inl k) + y (Sum.inr (Sum.inr (Sum.inl k.1)))
      - y (Sum.inr (Sum.inr (Sum.inr (Sum.inl k.1))))
      + ∑ j, g j u k * y (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, A]
  have h1 : ∑ x : N.Path, (if k = x then (-1 : ℝ) else 0) * y (Sum.inl x) = - y (Sum.inl k) := by
    simp [ite_mul, Finset.sum_ite_eq]
  have h2 : ∑ x : N.I, (if k.1 = x then (1 : ℝ) else 0) * y (Sum.inr (Sum.inr (Sum.inl x))) =
      y (Sum.inr (Sum.inr (Sum.inl k.1))) := by
    simp [ite_mul, Finset.sum_ite_eq]
  have h3 : ∑ x : N.I, (if k.1 = x then (-1 : ℝ) else 0) *
      y (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) =
      - y (Sum.inr (Sum.inr (Sum.inr (Sum.inl k.1)))) := by
    simp [ite_mul, Finset.sum_ite_eq]
  rw [h1, h2, h3]; simp; ring

lemma tmv_s (g : J → N.Flow → N.Flow) (u : N.Flow) (y : Row N J → ℝ) (j : J) :
    ((A g u)ᵀ *ᵥ y) (Sum.inr j) = - y (Sum.inr (Sum.inl j))
      - y (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) := by
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, A, ite_mul,
    Finset.sum_ite_eq']
  ring

lemma feas_iff (g : J → N.Flow → N.Flow) (u x : N.Flow) (s : J → ℝ) :
    A g u *ᵥ pack x s ≤ b g u ↔ x ∈ N.feasible ∧ (∀ j, 0 ≤ s j) ∧
      ∀ j, ∑ ip, g j u ip * x ip - s j ≤ Inst.totalExt g j u := by
  constructor
  · intro h
    refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun j => ?_, fun j => ?_⟩
    · have := h (Sum.inl ip); rw [mv_x] at this; simp [b] at this; linarith
    · have h1 := h (Sum.inr (Sum.inr (Sum.inl i)))
      have h2 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
      rw [mv_dem] at h1; rw [mv_dem'] at h2; simp only [b] at h1 h2; linarith
    · have := h (Sum.inr (Sum.inl j)); rw [mv_s] at this; simp [b] at this; linarith
    · have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))); rw [mv_ext] at this; simpa [b] using this
  · rintro ⟨⟨hx0, hxd⟩, hs, hj⟩ r
    rcases r with ip | j | i | i | j
    · rw [mv_x]; simp [b, hx0 ip]
    · rw [mv_s]; simp [b, hs j]
    · rw [mv_dem]; simp [b, hxd i]
    · rw [mv_dem']; simp [b, hxd i]
    · rw [mv_ext]; simpa [b] using hj j

end TCap

end CarbonPricingTraffic

open CarbonPricingTraffic CarbonPricingTraffic.TCap Matrix in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (cap : J → ℝ) (hcap : ∀ j, 0 ≤ cap j)
    (u : N.Flow) (hu : u ∈ N.feasible) :
    (∃ price : J → ℝ, (∀ j, 0 ≤ price j ∧ price j ≤ cap j) ∧
      N.IsWardrop (Inst.pricedCost τ g price) u) ↔
    ∀ x ∈ N.feasible, ∑ ip, τ u ip * u ip ≤
      ∑ ip, τ u ip * x ip + ∑ j, cap j * max 0 (∑ ip, g j u ip * x ip - Inst.totalExt g j u) := by
  classical
  constructor
  · rintro ⟨price, hprice, hWE⟩ x hx
    set c := Inst.pricedCost τ g price u with hc
    let μ : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
    have hμle : ∀ ip : N.Path, μ ip.1 ≤ c ip := fun ip =>
      Finset.inf'_le (fun p : N.P ip.1 => c ⟨ip.1, p⟩) (Finset.mem_univ ip.2)
    have hμeq : ∀ ip : N.Path, c ip * u ip = μ ip.1 * u ip := by
      intro ⟨i, p⟩
      rcases (hu.1 ⟨i, p⟩).lt_or_eq with h | h
      · have h1 : c ⟨i, p⟩ ≤ μ i := Finset.le_inf' _ _ (fun q _ => hWE.2 i p q h)
        have h2 := hμle ⟨i, p⟩
        have : c ⟨i, p⟩ = μ i := le_antisymm h1 h2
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
    have hexp : ∀ z : N.Flow, ∑ ip, c ip * z ip =
        ∑ ip, τ u ip * z ip + ∑ j, price j * ∑ ip, g j u ip * z ip := by
      intro z
      simp only [hc, Inst.pricedCost, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring
    have hlam : ∑ j, price j * ∑ ip, g j u ip * x ip - ∑ j, price j * ∑ ip, g j u ip * u ip ≤
        ∑ j, cap j * max 0 (∑ ip, g j u ip * x ip - Inst.totalExt g j u) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have e : price j * ∑ ip, g j u ip * x ip - price j * ∑ ip, g j u ip * u ip =
          price j * (∑ ip, g j u ip * x ip - Inst.totalExt g j u) := by
        rw [Inst.totalExt]; ring
      rw [e]
      obtain ⟨h0, h1⟩ := hprice j
      calc price j * (∑ ip, g j u ip * x ip - Inst.totalExt g j u)
          ≤ price j * max 0 (∑ ip, g j u ip * x ip - Inst.totalExt g j u) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) h0
        _ ≤ cap j * max 0 (∑ ip, g j u ip * x ip - Inst.totalExt g j u) :=
            mul_le_mul_of_nonneg_right h1 (le_max_left _ _)
    have e1 := hexp u
    have e2 := hexp x
    linarith
  · intro hopt
    have hP : ∃ v, A g u *ᵥ v ≤ b g u :=
      ⟨pack u 0, (feas_iff g u u 0).2 ⟨hu, fun _ => le_rfl, fun j => by simp [Inst.totalExt]⟩⟩
    let obj : Var N J → ℝ := Sum.elim (-τ u) (fun j => -cap j)
    let M : N.I → ℝ := fun i => ∑ p : N.P i, |τ u ⟨i, p⟩|
    let y0 : Row N J → ℝ := fun r => match r with
      | Sum.inl ip => τ u ip + M ip.1
      | Sum.inr (Sum.inl j) => cap j
      | Sum.inr (Sum.inr (Sum.inl i)) => M i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0
    have hD : ∃ y, 0 ≤ y ∧ (A g u)ᵀ *ᵥ y = obj := by
      refine ⟨y0, fun r => ?_, funext fun v => ?_⟩
      · rcases r with ip | j | i | i | j
        · show 0 ≤ τ u ip + M ip.1
          have : |τ u ip| ≤ M ip.1 := by
            obtain ⟨i, p⟩ := ip
            exact Finset.single_le_sum (f := fun p : N.P i => |τ u ⟨i, p⟩|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
          linarith [neg_abs_le (τ u ip)]
        · exact hcap j
        · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        · exact le_refl _
        · exact le_refl _
      · rcases v with k | j
        · rw [tmv_x]; simp [y0, obj]
        · rw [tmv_s]; simp [y0, obj]
    obtain ⟨vs, y, hvs, hy0, hAy, hval, hmax⟩ := LP.strong_duality_matrix (A g u) (b g u) obj hP hD
    have hu' : A g u *ᵥ pack u 0 ≤ b g u :=
      (feas_iff g u u 0).2 ⟨hu, fun _ => le_rfl, fun j => by simp [Inst.totalExt]⟩
    have h1 := hmax (pack u 0) hu'
    -- split the optimal vector
    set xs : N.Flow := fun k => vs (Sum.inl k) with hxs
    set ss : J → ℝ := fun j => vs (Sum.inr j) with hss
    have hvs' : vs = pack xs ss := by
      funext v; rcases v with k | j <;> rfl
    rw [hvs'] at hvs hval
    obtain ⟨hxsF, hss0, hxsj⟩ := (feas_iff g u xs ss).1 hvs
    have h2 := hopt xs hxsF
    have hdot : ∀ (x : N.Flow) (s : J → ℝ), obj ⬝ᵥ pack x s =
        - ∑ ip, τ u ip * x ip - ∑ j, cap j * s j := by
      intro x s
      simp [dotProduct, obj, pack, Fintype.sum_sum_type, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hcapb : ∑ j, cap j * max 0 (∑ ip, g j u ip * xs ip - Inst.totalExt g j u) ≤
        ∑ j, cap j * ss j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (max_le (hss0 j) (by linarith [hxsj j])) (hcap j)
    have hcu : obj ⬝ᵥ pack u 0 = b g u ⬝ᵥ y := by
      have h3 : obj ⬝ᵥ pack xs ss ≤ obj ⬝ᵥ pack u 0 := by
        rw [hdot, hdot]; simp; linarith
      rw [hvs'] at h1
      linarith
    have hyAu : y ⬝ᵥ (A g u *ᵥ pack u 0) = obj ⬝ᵥ pack u 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAy, dotProduct_comm]
    have hcs : y ⬝ᵥ (b g u - A g u *ᵥ pack u 0) = 0 := by
      rw [dotProduct_sub, hyAu, dotProduct_comm y (b g u), ← hcu, sub_self]
    have hcs' : ∑ ip, y (Sum.inl ip) * u ip = 0 := by
      rw [← hcs]
      simp only [dotProduct, Fintype.sum_sum_type, Pi.sub_apply, mv_x, mv_s, mv_dem,
        mv_dem', mv_ext, b, hu.2]
      simp [Inst.totalExt, pack]
    have hzero : ∀ ip, y (Sum.inl ip) * u ip = 0 :=
      fun ip => (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        mul_nonneg (hy0 (Sum.inl k)) (hu.1 k))).1 hcs' ip (Finset.mem_univ _)
    have hcost : ∀ k : N.Path,
        Inst.pricedCost τ g (fun j => y (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))) u k
        = y (Sum.inl k) - y (Sum.inr (Sum.inr (Sum.inl k.1)))
          + y (Sum.inr (Sum.inr (Sum.inr (Sum.inl k.1)))) := by
      intro k
      have := congrFun hAy (Sum.inl k)
      rw [tmv_x] at this
      simp only [Inst.pricedCost, obj, Sum.elim_inl, Pi.neg_apply] at this ⊢
      have e : ∑ j, y (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) * g j u k =
          ∑ j, g j u k * y (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [e]; linarith
    refine ⟨fun j => y (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))), fun j => ⟨hy0 _, ?_⟩, hu,
      fun i p q hp => ?_⟩
    · have := congrFun hAy (Sum.inr j)
      rw [tmv_s] at this
      simp only [obj, Sum.elim_inr] at this
      have := hy0 (Sum.inr (Sum.inl j))
      simp only [Pi.zero_apply] at this
      linarith
    have hy : y (Sum.inl ⟨i, p⟩) = 0 := by
      have := hzero ⟨i, p⟩
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hp.ne'
    rw [hcost, hcost, hy]
    have := hy0 (Sum.inl ⟨i, q⟩)
    simp only [Pi.zero_apply] at this
    linarith
