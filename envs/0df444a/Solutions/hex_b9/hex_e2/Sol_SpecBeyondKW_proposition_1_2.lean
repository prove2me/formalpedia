-- Prove2me | solution 1 for SpecBeyondKW.proposition_1_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:40:46.471979+00:00
-- url     : https://prove2.me/submissions/d4ee2760-76ba-440f-b5bf-bd4c23f944f1

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma
import Theorems.hex_4d.hex_ba.Thm_SpecBeyondKW_proposition_4_7

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW.Prop12

open SpecBeyondKW MixedCloning.Optimal

/-- The row `⟨w|` as a `1 × d` matrix. -/
def bra {d : ℕ} (w : Fin d → ℂ) : Matrix Unit (Fin d) ℂ := fun _ j => star (w j)

lemma pure_eq {d : ℕ} (w : Fin d → ℂ) : pure w = (bra w)ᴴ * bra w := by
  ext i j
  simp [MixedCloning.Optimal.pure, bra, mul_apply, conjTranspose_apply]

lemma bra_mul_conj {d : ℕ} {w : Fin d → ℂ} (hw : IsUnitVec w) :
    bra w * (bra w)ᴴ = 1 := by
  ext i j
  have h : (∑ k, ((‖w k‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum]; exact_mod_cast hw
  simp only [bra, mul_apply, conjTranspose_apply, star_star, Subsingleton.elim i j, one_apply_eq]
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  rfl

lemma pure_psd {d : ℕ} (w : Fin d → ℂ) : (pure w).PosSemidef := by
  rw [pure_eq]; exact posSemidef_conjTranspose_mul_self _

lemma pure_mul_self {d : ℕ} {w : Fin d → ℂ} (hw : IsUnitVec w) : pure w * pure w = pure w := by
  rw [pure_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (bra w), bra_mul_conj hw, Matrix.one_mul]

lemma rtr_pure_mul {d : ℕ} (w : Fin d → ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    rtr (pure w * M) = expect M w := by
  unfold rtr expect
  congr 1
  simp only [trace, diag, mul_apply, MixedCloning.Optimal.pure, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.star_def]; ring

lemma rtr_pure {d : ℕ} {w : Fin d → ℂ} (hw : IsUnitVec w) : rtr (pure w) = 1 := by
  unfold rtr
  rw [pure_eq, trace_mul_comm, bra_mul_conj hw]
  simp

section norms
open scoped Matrix.Norms.L2Operator

lemma opNorm_pure {d : ℕ} {w : Fin d → ℂ} (hw : IsUnitVec w) : opNorm (pure w) ≤ 1 := by
  unfold opNorm
  have h1 : ‖(bra w)ᴴ‖ * ‖(bra w)ᴴ‖ = 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose, bra_mul_conj hw,
      ← diagonal_one, l2_opNorm_diagonal]
    simp
  rw [pure_eq, l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose (bra w), h1]

end norms

lemma subGamma_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {v v' c : ℝ}
    (hv : v ≤ v') (h : IsSubGamma P X v c) : IsSubGamma P X v' c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun t ht => ⟨(h3 t ht).1, (h3 t ht).2.trans ?_⟩⟩
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact mul_le_mul_of_nonneg_right hv (sq_nonneg t)

end SpecBeyondKW.Prop12

open SpecBeyondKW MixedCloning.Optimal SpecBeyondKW.Prop12 in
theorem solution (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀)
    (w : Fin d → ℂ) (hw : IsUnitVec w) :
    IsSubGamma (mixJoint d r n ψ₀) (fun p => expect (mixEst n p.2) w)
      (4 / n * expect ρ w + 2 * d / (n : ℝ) ^ 2) (1 / n) := by
  have h0 := SpecBeyondKW.proposition_4_7 d r n hn hrd ρ hρ ψ₀ hψ₀ (pure w) (opNorm_pure hw)
  dsimp only at h0
  have h := h0.1 (pure_psd w)
  rw [pure_mul_self hw, rtr_pure hw, rtr_pure_mul] at h
  simp only [rtr_pure_mul] at h
  refine subGamma_mono ?_ h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrd' : (r : ℝ) ≤ d := by exact_mod_cast hrd
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith
