-- Prove2me | solution 1 for RiskBasedADL.shortfall_convex_piecewise_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:25:33.739812+00:00
-- url     : https://prove2.me/submissions/d5f08bbc-a02d-4b11-81a4-cb128d07eb4a

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_62.hex_4f.Def_StochasticProg_RecourseKKT_IsPiecewiseLinearOn

open StochasticProg.RecourseKKT RiskBasedADL RiskBasedADL.SingleAssetModel

namespace RBADL_MISC

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma poly_univ : IsPolyhedralSet (Set.univ : Set E) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

lemma poly_half (φ : E →ₗ[ℝ] ℝ) (u : ℝ) : IsPolyhedralSet {x : E | φ x ≤ u} :=
  ⟨1, fun _ => φ, fun _ => u, by ext x; simp⟩

lemma poly_inter {S T : Set E} (hS : IsPolyhedralSet S) (hT : IsPolyhedralSet T) :
    IsPolyhedralSet (S ∩ T) := by
  obtain ⟨k, φ, u, rfl⟩ := hS
  obtain ⟨m, ψ, v, rfl⟩ := hT
  refine ⟨k + m, Fin.append φ ψ, Fin.append u v, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Fin.forall_fin_add, Fin.append_left,
    Fin.append_right]

lemma pl_zero : IsPiecewiseLinearOn (fun _ : E => (0 : ℝ)) Set.univ :=
  ⟨1, fun _ => Set.univ, fun _ => 0, fun _ => poly_univ, by intro x _; simp, by intro i x _; simp⟩

lemma pl_add {f g : E → ℝ} (hf : IsPiecewiseLinearOn f Set.univ)
    (hg : IsPiecewiseLinearOn g Set.univ) : IsPiecewiseLinearOn (fun x => f x + g x) Set.univ := by
  obtain ⟨k, C, a, hC, hcov, ha⟩ := hf
  obtain ⟨m, D, b, hD, hcov', hb⟩ := hg
  refine ⟨k * m, fun l => C (finProdFinEquiv.symm l).1 ∩ D (finProdFinEquiv.symm l).2,
    fun l => a (finProdFinEquiv.symm l).1 + b (finProdFinEquiv.symm l).2,
    fun l => poly_inter (hC _) (hD _), ?_, ?_⟩
  · intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov (Set.mem_univ x))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov' (Set.mem_univ x))
    refine Set.mem_iUnion.2 ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hi, hj⟩
  · intro l x hx
    show f x + g x = _
    rw [ha _ x ⟨Set.mem_univ x, hx.2.1⟩, hb _ x ⟨Set.mem_univ x, hx.2.2⟩]
    rfl

lemma pl_max_lin (φ : E →ₗ[ℝ] ℝ) (c : ℝ) :
    IsPiecewiseLinearOn (fun x => max (φ x + c) 0) Set.univ := by
  refine ⟨2, ![{x | φ x ≤ -c}, {x | (-φ) x ≤ c}],
    ![0, φ.toAffineMap + AffineMap.const ℝ E c], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact poly_half φ (-c)
    · exact poly_half (-φ) c
  · intro x _
    simp only [Set.mem_iUnion]
    rcases le_total (φ x) (-c) with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simp; linarith⟩
  · intro i x hx
    fin_cases i
    · simp only [Set.mem_inter_iff] at hx
      have := hx.2
      simp at this
      simp
      linarith
    · simp only [Set.mem_inter_iff] at hx
      have := hx.2
      simp at this
      simp
      linarith

lemma conv_max_lin (φ : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x => max (φ x + c) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]
  have h1 := le_max_left (φ x + c) 0
  have h2 := le_max_left (φ y + c) 0
  have h3 := le_max_right (φ x + c) 0
  have h4 := le_max_right (φ y + c) 0
  apply max_le
  · have e : a * φ x + b * φ y + c = a * (φ x + c) + b * (φ y + c) := by
      linear_combination (-c) * hab
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 ha
    have := mul_le_mul_of_nonneg_left h2 hb
    linarith
  · positivity

lemma sum_conv_pl {ι : Type*} (s : Finset ι) (g : ι → E → ℝ)
    (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i) ∧ IsPiecewiseLinearOn (g i) Set.univ) :
    ConvexOn ℝ Set.univ (fun x => ∑ i ∈ s, g i x) ∧
      IsPiecewiseLinearOn (fun x => ∑ i ∈ s, g i x) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using convexOn_const (0 : ℝ) convex_univ, by simpa using pl_zero⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    obtain ⟨h3, h4⟩ := hg a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨h3.add h1, pl_add h4 h2⟩

end RBADL_MISC

open RBADL_MISC

theorem solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22) :
    (∀ i : Fin n,
      (∀ p : ℝ, ConvexOn ℝ Set.univ (fun x => M.shortfall i x p) ∧
        IsPiecewiseLinearOn (fun x => M.shortfall i x p) Set.univ) ∧
      (∀ x : ℝ, ConvexOn ℝ Set.univ (fun p => M.shortfall i x p) ∧
        IsPiecewiseLinearOn (fun p => M.shortfall i x p) Set.univ)) ∧
    (∀ i : Fin n, ∀ x ∈ Set.Icc 0 (M.q i), Monotone (fun p => M.shortfall i x p)) ∧
    (∀ p : ℝ, ConvexOn ℝ Set.univ (fun x => M.loss x p) ∧
      IsPiecewiseLinearOn (fun x => M.loss x p) Set.univ) ∧
    (∀ x : Fin n → ℝ, ConvexOn ℝ Set.univ (fun p => M.loss x p) ∧
      IsPiecewiseLinearOn (fun p => M.loss x p) Set.univ) ∧
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ M.q i) → Monotone (fun p => M.loss x p)) := by
  -- shortfall as a function of the allocation coordinate
  have hx : ∀ i p, (fun x => M.shortfall i x p) =
      fun x => max (((M.pτ - p) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) x +
        (-(M.q i * (M.pe i - p)) - M.m i)) 0 := by
    intro i p; funext x; unfold shortfall equity; simp only [LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]; congr 1; ring
  have hp : ∀ i x, (fun p => M.shortfall i x p) =
      fun p => max (((M.q i - x) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) p +
        (x * M.pτ - M.q i * M.pe i - M.m i)) 0 := by
    intro i x; funext p; unfold shortfall equity; simp only [LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]; congr 1; ring
  have hX : ∀ i p, (fun x : Fin n → ℝ => M.shortfall i (x i) p) =
      fun x => max (((M.pτ - p) • LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) x +
        (-(M.q i * (M.pe i - p)) - M.m i)) 0 := by
    intro i p; funext x; unfold shortfall equity; simp only [LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]; congr 1; ring
  have hmono : ∀ i, ∀ x ∈ Set.Icc 0 (M.q i), Monotone (fun p => M.shortfall i x p) := by
    intro i x hxi p p' hpp
    rw [hp]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    apply max_le_max _ le_rfl
    have : 0 ≤ M.q i - x := by linarith [hxi.2]
    nlinarith
  refine ⟨fun i => ⟨fun p => ?_, fun x => ?_⟩, hmono, fun p => ?_, fun x => ?_, ?_⟩
  · rw [hx]; exact ⟨conv_max_lin _ _, pl_max_lin _ _⟩
  · rw [hp]; exact ⟨conv_max_lin _ _, pl_max_lin _ _⟩
  · unfold loss
    exact sum_conv_pl Finset.univ (fun i (y : Fin n → ℝ) => M.shortfall i (y i) p)
      fun i _ => by rw [hX]; exact ⟨conv_max_lin _ _, pl_max_lin _ _⟩
  · unfold loss
    exact sum_conv_pl Finset.univ (fun i (p : ℝ) => M.shortfall i (x i) p)
      fun i _ => by rw [hp]; exact ⟨conv_max_lin _ _, pl_max_lin _ _⟩
  · intro x hxq p p' hpp
    unfold loss
    exact Finset.sum_le_sum fun i _ => hmono i (x i) ⟨(hxq i).1, (hxq i).2⟩ hpp
