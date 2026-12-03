-- Prove2me | solution 1 for SepQPTardos.Main.eq_14_relaxation_gap
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-12-03T06:30:15.554991+00:00
-- url     : https://prove2.me/submissions/77db82d6-6c79-4ee7-91b9-391b71b83dee

import Definitions.hex_6c.hex_77.Def_SepQPTardos_Main_Problem
import Definitions.hex_9f.hex_c9.Def_SepQPTardos_Main_Analysis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open SepQPTardos.Main Matrix

theorem solution {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (b : Fin r → ℝ)
    (q c : Fin m → ℝ) (xs : Fin m → ℝ) (πs : Fin r → ℝ) (F : Finset (Fin m))
    (hctx : Sec4Context A b q c xs πs F) :
    (∀ x ∈ PF A b F,
      Phi q c x - Phi q c xs =
          (1 / 2 : ℝ) * ∑ e ∈ Nset q, q e * (x e - xs e) ^ 2 +
            ∑ e ∈ Fᶜ, slack (castMat A) q c xs πs e * x e ∧
      0 ≤ (1 / 2 : ℝ) * ∑ e ∈ Nset q, q e * (x e - xs e) ^ 2 +
            ∑ e ∈ Fᶜ, slack (castMat A) q c xs πs e * x e) ∧
    IsMinimizer (PF A b F) (Phi q c) xs ∧
    ∀ z, IsMinimizer (PF A b F) (Phi q c) z →
      Phi q c z = Phi q c xs ∧ (∀ e ∈ Nset q, z e = xs e) ∧
        ∀ e, e ∉ F → 0 < z e → slack (castMat A) q c xs πs e = 0 := by
  classical
  rcases hctx with ⟨hq, ⟨⟨hAxs, hxs⟩, hslack, hcomp⟩, hF⟩
  let σ := slack (castMat A) q c xs πs
  let v := (castMat A)ᵀ *ᵥ πs
  change ∑ e, xs e * σ e = 0 at hcomp
  have multiplier (x : Fin m → ℝ) (hx : castMat A *ᵥ x = b) :
      (∑ e, x e * v e) = πs ⬝ᵥ b := by
    change x ⬝ᵥ ((castMat A)ᵀ *ᵥ πs) = _
    rw [dotProduct_transpose_mulVec, hx]

  have gap (x : Fin m → ℝ) (hx : x ∈ PF A b F) :
      Phi q c x - Phi q c xs =
        (1 / 2 : ℝ) * ∑ e ∈ Nset q, q e * (x e - xs e) ^ 2 + ∑ e ∈ Fᶜ, σ e * x e := by
    have hquad : (∑ e ∈ Nset q, q e * (x e - xs e) ^ 2) =
        ∑ e, q e * (x e - xs e) ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      have hn : ¬ 0 < q e := fun hp => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      rw [le_antisymm (le_of_not_gt hn) (hq e), zero_mul]
    have hlinear : (∑ e ∈ Fᶜ, σ e * x e) = ∑ e, σ e * x e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      change slack (castMat A) q c xs πs e * x e = 0
      rw [hF e (Finset.notMem_compl.mp he), zero_mul]
    have hexpand :
        (∑ e, (((1 / 2 : ℝ) * (q e * x e ^ 2) + c e * x e) -
          ((1 / 2 : ℝ) * (q e * xs e ^ 2) + c e * xs e))) =
        ∑ e, (((1 / 2 : ℝ) * (q e * (x e - xs e) ^ 2) + σ e * x e - xs e * σ e) +
          (x e * v e - xs e * v e)) := by
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [σ, slack, v]
      ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hexpand
    rw [Phi, Phi, hquad, hlinear]
    linarith only [hexpand, hcomp, multiplier x hx.1, multiplier xs hAxs]

  have quad_nonneg (x : Fin m → ℝ) (e : Fin m) : 0 ≤ q e * (x e - xs e) ^ 2 :=
    mul_nonneg (hq e) (sq_nonneg _)
  have linear_nonneg (x : Fin m → ℝ) (hx : x ∈ PF A b F) (e : Fin m) (he : e ∈ Fᶜ) :
      0 ≤ σ e * x e :=
    mul_nonneg (hslack e) (hx.2 e (Finset.mem_compl.mp he))
  have gap_nonneg (x : Fin m → ℝ) (hx : x ∈ PF A b F) :
      0 ≤ (1 / 2 : ℝ) * ∑ e ∈ Nset q, q e * (x e - xs e) ^ 2 + ∑ e ∈ Fᶜ, σ e * x e :=
    add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => quad_nonneg x e))
      (Finset.sum_nonneg (linear_nonneg x hx))
  have hmin : IsMinimizer (PF A b F) (Phi q c) xs := by
    refine ⟨⟨hAxs, fun e _ => hxs e⟩, ?_⟩
    intro x hx
    apply sub_nonneg.mp
    rw [gap x hx]
    exact gap_nonneg x hx
  refine ⟨fun x hx => ⟨gap x hx, gap_nonneg x hx⟩, hmin, ?_⟩
  intro z hz
  have hval := le_antisymm (hz.2 xs hmin.1) (hmin.2 z hz.1)
  have hgap := gap z hz.1
  rw [hval, sub_self] at hgap
  have hquad := Finset.sum_nonneg (s := Nset q) (fun e _ => quad_nonneg z e)
  have hlinear := Finset.sum_nonneg (linear_nonneg z hz.1)
  have hzquad : (∑ e ∈ Nset q, q e * (z e - xs e) ^ 2) = 0 := by
    linarith only [hgap, hquad, hlinear]
  have hzlinear : (∑ e ∈ Fᶜ, σ e * z e) = 0 := by
    linarith only [hgap, hzquad]
  refine ⟨hval, ?_, ?_⟩
  · intro e he
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => quad_nonneg z i)).mp hzquad e he
    have hpos : 0 < q e := (Finset.mem_filter.mp he).2
    have hsquare := (mul_eq_zero.mp hterm).resolve_left hpos.ne'
    exact sub_eq_zero.mp (by simpa using hsquare)
  · intro e he hpos
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (linear_nonneg z hz.1)).mp hzlinear e
      (Finset.mem_compl.mpr he)
    exact (mul_eq_zero.mp hterm).resolve_right hpos.ne'
