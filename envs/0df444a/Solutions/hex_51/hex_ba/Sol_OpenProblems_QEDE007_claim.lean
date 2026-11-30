-- Prove2me | solution 1 for OpenProblems.QEDE007.claim
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T22:52:18.442992+00:00
-- url     : https://prove2.me/submissions/2d1c2a89-f47b-4480-b1c1-1099aca72e97

import Mathlib
import Definitions.hex_4d.hex_d1.Def_QED_E007
import Definitions.hex_f7.hex_5d.Def_QED_E007_Vortex
import Theorems.hex_17.hex_0a.Thm_OpenProblems_QEDE007_frozen_vortex_exists
import Theorems.hex_62.hex_62.Thm_OpenProblems_QEDE007_noncentral_edge_of_nonconstant

namespace OpenProblems.QEDE007
noncomputable section

open Classical

/-- Iterating `rot` four times is the identity. -/
lemma rot_four {n : ℕ} (p : Pt n) : rot^[4] p = p := by
  ext <;> simp [rot, Fin.rev_rev]

/-- The `k`-th and `(k+1)`-st vertices of a plaquette are related by `rot`. -/
lemma plaquette_succ (n : ℕ) (h : Fin (n + 1)) (k : Fin 4) :
    plaquette n h (k + 1) = rot (plaquette n h k) := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · exact (rot_four _).symm

/-- `rot` preserves the vertical coordinate, hence so does any iterate of it. -/
lemma rot_iterate_z {n : ℕ} (k : ℕ) (p : Pt n) : (rot^[k] p).2.2 = p.2.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (show (rot (rot^[k] p)).2.2 = (rot^[k] p).2.2 from rfl).trans ih

/-- Every vertex of a central plaquette lies on the surface. -/
lemma plaquette_onSurface (n : ℕ) (h : Fin (n + 1))
    (hh : h = 0 ∨ h = Fin.last n) (k : Fin 4) :
    OnSurface (plaquette n h k) := by
  rcases hh with rfl | rfl
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp [plaquette, rot_iterate_z]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    simp [plaquette, rot_iterate_z]

/-- `cos` of an odd multiple of `π/2` is zero. -/
lemma cos_quarter_shift (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (m : ℤ) :
    Real.cos (σ * (Real.pi / 2) + 2 * Real.pi * (m : ℝ)) = 0 := by
  rcases hσ with rfl | rfl
  · have h0 : Real.cos (Real.pi / 2 + (m : ℝ) * (2 * Real.pi)) = 0 := by
      rw [Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
    convert h0 using 2 <;> ring
  · have h0 : Real.cos (-(Real.pi / 2) + (m : ℝ) * (2 * Real.pi)) = 0 := by
      rw [Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi_div_two]
    convert h0 using 2 <;> ring

/-- By rotational symmetry, the Kuramoto weight of a central-plaquette edge
vanishes. -/
lemma cos_central_zero {n : ℕ} {θ : Pt n → ℝ} (hsym : IsRotSymmetric θ)
    {i j : Pt n} (hc : IsCentralPlaquetteEdge n i j) :
    Real.cos (θ j - θ i) = 0 := by
  obtain ⟨σ, hσ, hshift⟩ := hsym
  obtain ⟨h, hh, k, hcase⟩ := hc
  have hrot : plaquette n h (k + 1) = rot (plaquette n h k) := plaquette_succ n h k
  have hsurf : OnSurface (plaquette n h k) := plaquette_onSurface n h hh k
  obtain ⟨m, hm⟩ := hshift (plaquette n h k) hsurf
  rw [← hrot] at hm
  have hshift' : θ (plaquette n h (k + 1)) - θ (plaquette n h k) =
      σ * (Real.pi / 2) + 2 * Real.pi * (m : ℝ) := by linarith
  rcases hcase with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · subst hi
    subst hj
    rw [hshift']
    exact cos_quarter_shift σ hσ m
  · subst hi
    subst hj
    rw [show θ (plaquette n h k) - θ (plaquette n h (k + 1)) =
        -(θ (plaquette n h (k + 1)) - θ (plaquette n h k)) by ring,
      Real.cos_neg, hshift']
    exact cos_quarter_shift σ hσ m

end
end OpenProblems.QEDE007

open OpenProblems.QEDE007

theorem solution : Claim := by
  classical
  intro n hn h3
  obtain ⟨θ, heq, hsym, hwt, hwb, hpos⟩ := frozen_vortex_exists n hn h3
  refine ⟨θ, heq, hsym, hwt, hwb, ?_⟩
  intro x hx
  obtain ⟨i, j, _hiS, _hjS, hij, hnc, hxij⟩ :=
    noncentral_edge_of_nonconstant n hn h3 x hx
  have hterm :
      0 < (if Adj i j then Real.cos (θ j - θ i) * (x j - x i) ^ 2 else 0) := by
    rw [if_pos hij]
    exact mul_pos (hpos i j hij hnc)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hxij)))
  have hnonneg : ∀ i j : Pt n,
      0 ≤ (if Adj i j then Real.cos (θ j - θ i) * (x j - x i) ^ 2 else 0) := by
    intro i j
    split_ifs with hij'
    · by_cases hc : IsCentralPlaquetteEdge n i j
      · have hcos0 : Real.cos (θ j - θ i) = 0 := cos_central_zero hsym hc
        simp [hcos0]
      · exact mul_nonneg (le_of_lt (hpos i j hij' hc)) (sq_nonneg _)
    · exact le_refl 0
  have hinner :
      0 < ∑ j : Pt n,
        (if Adj i j then Real.cos (θ j - θ i) * (x j - x i) ^ 2 else 0) := by
    exact Finset.sum_pos' (fun j _ => hnonneg i j)
      ⟨j, Finset.mem_univ j, hterm⟩
  have houter :
      0 < ∑ i : Pt n, ∑ j : Pt n,
        (if Adj i j then Real.cos (θ j - θ i) * (x j - x i) ^ 2 else 0) := by
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => hnonneg i j))
      ⟨i, Finset.mem_univ i, hinner⟩
  exact houter
