-- Prove2me | solution 1 for DeFinettiAnyDist.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:26:47.886225+00:00
-- url     : https://prove2.me/submissions/acb93b2f-7a19-477b-bad9-3bb2318db069

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting

open Matrix
open scoped Kronecker ComplexOrder

open DeFinettiAnyDist

section aux
open scoped MatrixOrder Matrix.Norms.L2Operator

private lemma opnorm_facts {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (X : Matrix A A ℂ) (hX : X.PosSemidef) (htr : X.trace = 1) :
    WHMultiplicativity.schattenNorm ⊤ X ≤ 1 ∧
    ((((WHMultiplicativity.schattenNorm ⊤ X : ℝ) : ℂ) • (1 : Matrix A A ℂ)) - X).PosSemidef := by
  have hn : WHMultiplicativity.schattenNorm ⊤ X = ‖X‖ := by
    simp only [WHMultiplicativity.schattenNorm, if_true]
    rfl
  rw [hn]
  constructor
  · have hspec : ‖X‖ ∈ spectrum ℝ X := CStarAlgebra.norm_mem_spectrum_of_nonneg hX.nonneg
    rw [hX.1.spectrum_real_eq_range_eigenvalues] at hspec
    obtain ⟨i, hi⟩ := hspec
    rw [← hi]
    have hsum : ∑ j, hX.1.eigenvalues j = 1 := by
      have h := hX.1.trace_eq_sum_eigenvalues
      rw [htr] at h
      have h' : ((∑ j, hX.1.eigenvalues j : ℝ) : ℂ) = 1 := by
        rw [h, Complex.ofReal_sum]; rfl
      exact_mod_cast h'
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
  · have h := IsSelfAdjoint.le_algebraMap_norm_self (a := X) hX.1
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] at h
    have he : (((‖X‖ : ℝ) : ℂ) • (1 : Matrix A A ℂ)) = ‖X‖ • (1 : Matrix A A ℂ) := by
      ext i j
      simp [Matrix.smul_apply, Matrix.one_apply]
    rw [he]
    exact h

private lemma tau_trace (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    (tau α).trace = 1 := by
  unfold tau
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end aux

theorem solution {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsState ρ) :
    (Fintype.card A : ℝ)⁻¹ ≤ choiCost ρ ∧ choiCost ρ ≤ 1 ∧
      IsState (choiCompletion ρ) ∧ ptraceR (choiCompletion ρ) = tau A ∧
      (choiCompletion ρ - ((choiCost ρ : ℝ) : ℂ) • ρ).PosSemidef ∧
      (((choiCost ρ : ℝ) : ℂ) • ρ).PosSemidef := by
  set ρA := ptraceR ρ with hρA
  have hρA_eq : ρA = ∑ b : B, ρ.submatrix (fun i => (i, b)) (fun i => (i, b)) := by
    ext i j
    simp [hρA, ptraceR, Matrix.sum_apply]
  have hpsd : ρA.PosSemidef := by
    rw [hρA_eq]
    exact Matrix.posSemidef_sum _ (fun b _ => hρ.1.submatrix _)
  have htr : ρA.trace = 1 := by
    rw [← hρ.2]
    simp only [hρA, ptraceR, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  obtain ⟨hn1, hle⟩ := opnorm_facts ρA hpsd htr
  set nrm := WHMultiplicativity.schattenNorm ⊤ ρA with hnrm
  set d : ℝ := (Fintype.card A : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have htr2 : (((nrm : ℝ) : ℂ) • (1 : Matrix A A ℂ) - ρA).trace = ((nrm * d - 1 : ℝ) : ℂ) := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, htr, hd]
    push_cast
    ring
  have hdn : 1 ≤ d * nrm := by
    have h := hle.trace_nonneg
    rw [htr2] at h
    have h' := Complex.zero_le_real.mp h
    linarith
  have hn0 : 0 < nrm := by
    by_contra hcon
    have hcon' : nrm ≤ 0 := le_of_not_gt hcon
    nlinarith
  have hc : choiCost ρ = 1 / (d * nrm) := rfl
  have hc0 : 0 < choiCost ρ := by rw [hc]; positivity
  have hcn : choiCost ρ * nrm = d⁻¹ := by
    rw [hc]; field_simp
  have hcC : (0 : ℂ) ≤ ((choiCost ρ : ℝ) : ℂ) := Complex.zero_le_real.mpr hc0.le
  -- the key identity
  have hkey : tau A - ((choiCost ρ : ℝ) : ℂ) • ρA =
      ((choiCost ρ : ℝ) : ℂ) • (((nrm : ℝ) : ℂ) • (1 : Matrix A A ℂ) - ρA) := by
    rw [smul_sub, smul_smul, tau]
    congr 2
    rw [← Complex.ofReal_mul, hcn, hd]
    push_cast
    ring
  have hK : (tau A - ((choiCost ρ : ℝ) : ℂ) • ρA).PosSemidef := by
    rw [hkey]
    exact hle.smul hcC
  have htauB : (tau B).PosSemidef := by
    unfold tau
    refine Matrix.PosSemidef.one.smul ?_
    have : ((Fintype.card B : ℂ))⁻¹ = (((Fintype.card B : ℝ))⁻¹ : ℝ) := by push_cast; rfl
    rw [this]
    exact Complex.zero_le_real.mpr (by positivity)
  have hcomp : choiCompletion ρ = ((choiCost ρ : ℝ) : ℂ) • ρ +
      (tau A - ((choiCost ρ : ℝ) : ℂ) • ρA) ⊗ₖ tau B := rfl
  -- partial trace facts
  have hpt_add : ∀ X Y : Matrix (A × B) (A × B) ℂ, ptraceR (X + Y) = ptraceR X + ptraceR Y := by
    intro X Y; ext i j; simp [ptraceR, Finset.sum_add_distrib]
  have hpt_smul : ∀ (c : ℂ) (X : Matrix (A × B) (A × B) ℂ), ptraceR (c • X) = c • ptraceR X := by
    intro c X; ext i j; simp [ptraceR, Finset.mul_sum]
  have hpt_kron : ∀ (P : Matrix A A ℂ) (Q : Matrix B B ℂ), ptraceR (P ⊗ₖ Q) = Q.trace • P := by
    intro P Q; ext i j
    simp [ptraceR, Matrix.kroneckerMap_apply, Matrix.trace, ← Finset.mul_sum, mul_comm]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, hρ.1.smul hcC⟩
  · rw [hc, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  · rw [hc]
    exact (div_le_one (by positivity)).mpr hdn
  · rw [hcomp]
    exact (hρ.1.smul hcC).add (hK.kronecker htauB)
  · rw [hcomp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_kronecker, hρ.2, tau_trace B,
      Matrix.trace_sub, tau_trace A, Matrix.trace_smul, htr]
    simp
  · rw [hcomp, hpt_add, hpt_smul, hpt_kron, tau_trace B, one_smul]
    abel
  · rw [hcomp, add_sub_cancel_left]
    exact hK.kronecker htauB
