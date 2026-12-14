-- Prove2me | solution 1 for SphereSOS.Rate.proposition_17
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:26:08.145902+00:00
-- url     : https://prove2.me/submissions/d3dac456-c088-4058-b0ab-85c3b576241b

import Mathlib
import Definitions.hex_bc.hex_8a.Def_SphereSOS_Rate_Setting

open SphereSOS.Rate

namespace P2M_793be1d6

open MvPolynomial

/-- Evaluating the scalarisation `∑ a b, (y a * y b) • G a b` gives the quadratic form. -/
lemma eval_scalarise {d k : ℕ} (y : Fin k → ℝ)
    (G : Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) ℝ)) (z : Fin d → ℝ) :
    MvPolynomial.eval z (∑ a, ∑ b, (y a * y b) • G a b) =
      dotProduct y (Matrix.mulVec (evalM z G) y) := by
  simp only [map_sum, MvPolynomial.smul_eval, dotProduct, Matrix.mulVec, evalM,
    Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma laplacian_scalarise {d k : ℕ} (y : Fin k → ℝ)
    (G : Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) ℝ)) :
    laplacian (∑ a, ∑ b, (y a * y b) • G a b) =
      ∑ a, ∑ b, (y a * y b) • laplacian (G a b) := by
  unfold laplacian
  simp only [map_sum, Derivation.map_smul, Finset.smul_sum]
  calc _ = ∑ a, ∑ i : Fin d, ∑ b,
        (y a * y b) • (pderiv i) ((pderiv i) (G a b)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        exact Finset.sum_comm

lemma homog_scalarise {d k : ℕ} (y : Fin k → ℝ) (m : ℕ)
    (G : Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) ℝ))
    (hG : ∀ a b, (G a b).IsHomogeneous m) :
    (∑ a, ∑ b, (y a * y b) • G a b).IsHomogeneous m := by
  rw [← MvPolynomial.mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun b _ => ?_))
  refine Submodule.smul_mem _ _ ?_
  rw [MvPolynomial.mem_homogeneousSubmodule]
  exact hG a b

end P2M_793be1d6

theorem solution (n d k : ℕ) (B M : ℝ)
    (F : Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) ℝ))
    (H : Fin (n + 1) → Matrix (Fin k) (Fin k) (MvPolynomial (Fin d) ℝ))
    (hB : PropFiveBound n d B)
    (hdeg : ∀ a b, (F a b).IsHomogeneous (2 * n))
    (hsymm : ∀ x, (evalM x F).IsSymm)
    (hdecomp : ∀ a b, IsHarmonicDecomp n (F a b) (fun j => H j a b))
    (hM : ∀ x ∈ sphere d, ∀ y : Fin k → ℝ,
      (∑ i, y i ^ 2) = 1 → |dotProduct y (Matrix.mulVec (evalM x F) y)| ≤ M) :
    ∀ j x, x ∈ sphere d → ∀ y : Fin k → ℝ,
      (∑ i, y i ^ 2) = 1 → |dotProduct y (Matrix.mulVec (evalM x (H j)) y)| ≤ B * M := by
  intro j x hx y hy
  have hfhom : (∑ a, ∑ b, (y a * y b) • F a b).IsHomogeneous (2 * n) :=
    P2M_793be1d6.homog_scalarise y (2 * n) F hdeg
  have hdec : IsHarmonicDecomp n (∑ a, ∑ b, (y a * y b) • F a b)
      (fun m => ∑ a, ∑ b, (y a * y b) • H m a b) := by
    refine ⟨?_, ?_, ?_⟩
    · intro m
      exact P2M_793be1d6.homog_scalarise y (2 * (m : ℕ)) (H m) (fun a b => (hdecomp a b).1 m)
    · intro m
      simp only
      rw [P2M_793be1d6.laplacian_scalarise]
      simp [fun a b => (hdecomp a b).2.1 m]
    · have hF : ∀ a b, F a b = ∑ m : Fin (n + 1), normSqPoly d ^ (n - (m : ℕ)) * H m a b :=
        fun a b => (hdecomp a b).2.2
      calc (∑ a, ∑ b, (y a * y b) • F a b)
          = ∑ a, ∑ b, ∑ m : Fin (n + 1),
              normSqPoly d ^ (n - (m : ℕ)) * ((y a * y b) • H m a b) := by
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
            rw [hF a b, Finset.smul_sum]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [mul_smul_comm]
        _ = ∑ m : Fin (n + 1), normSqPoly d ^ (n - (m : ℕ)) *
              ∑ a, ∑ b, (y a * y b) • H m a b := by
            simp only [Finset.mul_sum]
            calc _ = ∑ a, ∑ m : Fin (n + 1), ∑ b,
                  normSqPoly d ^ (n - (m : ℕ)) * ((y a * y b) • H m a b) := by
                    refine Finset.sum_congr rfl (fun a _ => ?_)
                    exact Finset.sum_comm
              _ = _ := Finset.sum_comm
  have hfM : ∀ z ∈ sphere d, |MvPolynomial.eval z (∑ a, ∑ b, (y a * y b) • F a b)| ≤ M := by
    intro z hz
    rw [P2M_793be1d6.eval_scalarise]
    exact hM z hz y hy
  have := hB _ _ hfhom hdec M hfM j x hx
  rw [P2M_793be1d6.eval_scalarise] at this
  exact this

