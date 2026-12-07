-- Prove2me | solution 1 for FiniteEnergyPlane.exists_supBounded_linearFunctionals_of_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-07T17:56:50.146817+00:00
-- url     : https://prove2.me/submissions/a185dd55-9045-41f8-a7ce-d49f88fa62c6

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Theorems.hex_40.hex_2d.Thm_FiniteEnergyPlane_exists_det_ne_zero_of_span_eq_top

namespace FiniteEnergyPlane

theorem exists_supBounded_linearFunctionals_of_linearIndependent_aux {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set α) (f : Fin 4 → α → E)
    (hf : ∀ a : Fin 3 → ℝ, (∀ z ∈ S, ∑ j, a j • f (Fin.castSucc j) z = 0) → a = 0) :
    ∃ (C : ℝ) (ℓ : Fin 4 → (α → E) →ₗ[ℝ] ℝ),
      (∀ i (h : α → E) (b : ℝ), (∀ z ∈ S, ‖h z‖ ≤ b) → |ℓ i h| ≤ C * b) ∧
      (Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (f (Fin.castSucc j))).det ≠ 0 ∧
      ∀ a : Fin 4 → ℝ, (∀ i, ℓ i (∑ j, a j • f j) = 0) → ∀ z ∈ S, ∑ j, a j • f j z = 0 := by
  classical
  -- point evaluations composed with continuous functionals
  let ι := {p : α × StrongDual ℝ E // p.1 ∈ S}
  let ev : ι → (α → E) →ₗ[ℝ] ℝ := fun p =>
    ((p.1.2 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ).comp (LinearMap.proj p.1.1)
  have hev : ∀ p h, ev p h = p.1.2 (h p.1.1) := fun _ _ => rfl
  let T : (Fin 4 → ℝ) →ₗ[ℝ] (α → E) := Fintype.linearCombination ℝ f
  have hT : ∀ a : Fin 4 → ℝ, ∑ j, a j • f j = T a := fun a =>
    (Fintype.linearCombination_apply ℝ f a).symm
  have hTz : ∀ a z, ∑ j, a j • f j z = T a z := fun a z => by
    rw [← hT, Finset.sum_apply]; rfl
  -- separation: `T a` vanishes on `S` iff every evaluation of it vanishes
  have hsep : ∀ a, (∀ p : ι, ev p (T a) = 0) → ∀ z ∈ S, T a z = 0 := by
    intro a ha z hz
    exact NormedSpace.eq_zero_of_forall_dual_eq_zero ℝ fun φ => ha ⟨(z, φ), hz⟩
  -- projected rows span `ℝ³`
  let g : ι → Fin 3 → ℝ := fun p j => ev p (f (Fin.castSucc j))
  have hg : Submodule.span ℝ (Set.range g) = ⊤ := by
    by_contra hne
    obtain ⟨F, hF0, hFk⟩ :=
      Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let c : Fin 3 → ℝ := fun j => F (fun k => if j = k then 1 else 0)
    have hFc : ∀ x, F x = ∑ j, x j * c j := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ F x]; rfl
    have hc : c = 0 := by
      refine hf c fun z hz => ?_
      refine NormedSpace.eq_zero_of_forall_dual_eq_zero ℝ fun φ => ?_
      have h0 : F (g ⟨(z, φ), hz⟩) = 0 := hFk (Submodule.subset_span ⟨_, rfl⟩)
      rw [hFc] at h0
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [g, hev]
      ring
    apply hF0
    ext x
    simp [hFc, hc]
  obtain ⟨e, he⟩ := exists_det_ne_zero_of_span_eq_top g hg
  -- the three chosen rows determine `T b` up to its last coordinate
  have hP : ∀ b : Fin 4 → ℝ, (∀ i, ev (e i) (T b) = 0) → b (Fin.last 3) = 0 → b = 0 := by
    intro b hb hlast
    have hmv : Matrix.mulVec (Matrix.of fun i j => g (e i) j) (fun j => b (Fin.castSucc j)) = 0 := by
      funext i
      have := hb i
      rw [← hT, map_sum, Fin.sum_univ_castSucc] at this
      simp only [map_smul, hlast, zero_smul, map_zero, add_zero, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans this
      exact mul_comm _ _
    have h3 := Matrix.eq_zero_of_mulVec_eq_zero he hmv
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · exact hlast
    · exact congrFun h3 j
  -- a fourth evaluation completing the three
  have hq : ∃ q : ι, ∀ b, (∀ i, ev (e i) (T b) = 0) → ev q (T b) = 0 →
      ∀ p : ι, ev p (T b) = 0 := by
    by_cases H : ∀ p : ι, ∀ b, (∀ i, ev (e i) (T b) = 0) → ev p (T b) = 0
    · exact ⟨e 0, fun b hb _ p => H p b hb⟩
    · push_neg at H
      obtain ⟨q, b₀, hb₀, hq₀⟩ := H
      refine ⟨q, fun b hb hqb p => ?_⟩
      have hlast0 : b₀ (Fin.last 3) ≠ 0 := by
        intro h0
        apply hq₀
        rw [hP b₀ hb₀ h0, map_zero, map_zero]
      set t := b (Fin.last 3) / b₀ (Fin.last 3)
      have hd : b - t • b₀ = 0 := by
        refine hP _ (fun i => ?_) ?_
        · rw [map_sub, map_smul, map_sub, map_smul, hb i, hb₀ i, smul_zero, sub_zero]
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
          field_simp
          ring
      have hbt : b = t • b₀ := sub_eq_zero.1 hd
      have ht : t = 0 := by
        rw [hbt, map_smul, map_smul, smul_eq_mul] at hqb
        exact (mul_eq_zero.1 hqb).resolve_right hq₀
      rw [hbt, ht, zero_smul, map_zero, map_zero]
  obtain ⟨q, hqP⟩ := hq
  let P : Fin 4 → ι := Fin.snoc (α := fun _ => ι) e q
  have hPc : ∀ i : Fin 3, P (Fin.castSucc i) = e i := fun i => Fin.snoc_castSucc (α := fun _ => ι) ..
  have hPl : P (Fin.last 3) = q := Fin.snoc_last (α := fun _ => ι) ..
  refine ⟨∑ i, ‖(P i).1.2‖, fun i => ev (P i), ?_, ?_, ?_⟩
  · intro i h b hb
    have hz := hb (P i).1.1 (P i).2
    have hb0 : 0 ≤ b := (norm_nonneg _).trans hz
    rw [hev]
    calc |(P i).1.2 (h (P i).1.1)| = ‖(P i).1.2 (h (P i).1.1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(P i).1.2‖ * ‖h (P i).1.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(P i).1.2‖ * b := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ ≤ (∑ i, ‖(P i).1.2‖) * b :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun i => ‖(P i).1.2‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) hb0
  · have hM : (Matrix.of fun i j : Fin 3 => ev (P (Fin.castSucc i)) (f (Fin.castSucc j)))
        = Matrix.of fun i j => g (e i) j := by
      ext i j
      simp only [Matrix.of_apply, hPc, g]
    show (Matrix.of fun i j : Fin 3 => ev (P (Fin.castSucc i)) (f (Fin.castSucc j))).det ≠ 0
    rw [hM]
    exact he
  · intro a ha z hz
    rw [hTz]
    rw [hT] at ha
    refine hsep a (hqP a (fun i => ?_) ?_) z hz
    · have := ha (Fin.castSucc i)
      simp only at this
      rwa [hPc] at this
    · have := ha (Fin.last 3)
      simp only at this
      rwa [hPl] at this

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set α) (f : Fin 4 → α → E)
    (hf : ∀ a : Fin 3 → ℝ, (∀ z ∈ S, ∑ j, a j • f (Fin.castSucc j) z = 0) → a = 0) :
    ∃ (C : ℝ) (ℓ : Fin 4 → (α → E) →ₗ[ℝ] ℝ),
      (∀ i (h : α → E) (b : ℝ), (∀ z ∈ S, ‖h z‖ ≤ b) → |ℓ i h| ≤ C * b) ∧
      (Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (f (Fin.castSucc j))).det ≠ 0 ∧
      ∀ a : Fin 4 → ℝ, (∀ i, ℓ i (∑ j, a j • f j) = 0) → ∀ z ∈ S, ∑ j, a j • f j z = 0 :=
  exists_supBounded_linearFunctionals_of_linearIndependent_aux S f hf
