-- Prove2me | solution 1 for RennerKoenig.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T11:14:34.585656+00:00
-- url     : https://prove2.me/submissions/f16e5231-8fcf-46b9-8917-68a6e575a994

import Mathlib
import Definitions.hex_4a.hex_22.Def_QAlgorithms_Papers_Independent_Dependency50_P13
import Definitions.hex_cd.hex_36.Def_RennerKoenig_tr
import Definitions.hex_01.hex_f5.Def_RennerKoenig_rankOp

open RennerKoenig QAlgorithms.Papers.Independent.Dependency50.P13
open scoped InnerProductSpace

open ContinuousLinearMap
open scoped ComplexOrder ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem parseval_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖^2) (‖x‖^2) := by
  have hh := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  convert hh using 1
  · ext i
    change _ = (inner ℂ x (b i) * inner ℂ (b i) x).re
    rw [mul_comm, ← inner_conj_symm x (b i), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · rw [inner_self_eq_norm_sq_to_K]
    change ‖x‖^2 = ((Complex.ofReal ‖x‖)^2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem extend_fin {r : ℕ} {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (g : Fin r → M) :
      HasSum (fun i : ℕ => if hi : i < r then g ⟨i,hi⟩ else 0) (∑ i, g i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    simp [show ¬ i < r by simpa using hi]

private theorem nuclear_fin {r : ℕ} (A : H →L[ℂ] H) (u v : Fin r → H)
    (h : ∀ x, A x = ∑ i, (inner ℂ (v i) x) • u i) :
    traceNormValue A ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
  classical
  let U (i : ℕ) := if hi : i < r then u ⟨i,hi⟩ else 0
  let V (i : ℕ) := if hi : i < r then v ⟨i,hi⟩ else 0
  have cost : HasSum (fun i => ‖U i‖*‖V i‖) (∑ i, ‖u i‖*‖v i‖) := by
    convert extend_fin (fun i => ‖u i‖*‖v i‖) using 1
    ext i; by_cases hi : i<r <;> simp [U,V,hi]
  have rep : NuclearRepresentation A U V := by
    refine ⟨cost.summable,fun x => ?_⟩
    rw [h x, ← (extend_fin (fun i => (inner ℂ (v i) x) • u i)).tsum_eq]
    apply tsum_congr
    intro i; by_cases hi : i<r <;> simp [U,V,hi]
  let c := ∑' i, ENNReal.ofReal (‖U i‖ * ‖V i‖)
  have hc : c = ENNReal.ofReal (∑ i, ‖u i‖*‖v i‖) := by
    rw [← cost.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) cost.summable]
  have hh := ENNReal.toReal_mono (show c ≠ ⊤ by rw [hc]; exact ENNReal.ofReal_ne_top)
    (sInf_le (s := {a : ℝ≥0∞ | ∃ u v : ℕ → H, NuclearRepresentation A u v ∧
      a = ∑' i, ENNReal.ofReal (‖u i‖*‖v i‖)}) (show c ∈ _ from ⟨U,V,rep,rfl⟩))
  rw [hc, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by positivity)] at hh
  exact hh

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H)
    (hA : A * ContinuousLinearMap.adjoint A = ContinuousLinearMap.adjoint A * A)
    (hfin : FiniteDimensional ℂ (LinearMap.range
    (A : H →ₗ[ℂ] H))) :
    traceNormValue A ≤ Real.sqrt (rankOp A) * Real.sqrt (tr (A * ContinuousLinearMap.adjoint A)).re := by
  classical
  let V := LinearMap.range (A : H →ₗ[ℂ] H)
  let r := Module.finrank ℂ V
  let b := stdOrthonormalBasis ℂ V
  let u (i : Fin r) : H := (b i : V)
  let v (i : Fin r) := A.adjoint (u i)
  have hu (i : Fin r) : ‖u i‖ = 1 := b.orthonormal.norm_eq_one i
  have expansion (x : H) : A x = ∑ i, inner ℂ (v i) x • u i := by
    let y : V := ⟨A x, ⟨x,rfl⟩⟩
    have hh := congrArg (fun z : V => (z : H)) (b.sum_repr y)
    simpa [v,adjoint_inner_left,OrthonormalBasis.repr_apply_apply, u, y,Submodule.coe_sum] using hh.symm
  have diag (x : H) : (inner ℂ x ((A * A.adjoint) x)).re = ∑ i, ‖inner ℂ (v i) x‖^2 := by
    rw [hA]
    change (inner ℂ x (A.adjoint (A x))).re = _
    rw [adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    let y : V := ⟨A x,⟨x,rfl⟩⟩
    have pp := (parseval_sq b.toHilbertBasis y).tsum_eq
    simp only [tsum_fintype] at pp
    simpa [v,adjoint_inner_left,u,y,← Complex.ofReal_pow] using pp.symm
  let B := chosenBasis H
  have hs (i : Fin r) : HasSum (fun j => ‖inner ℂ (v i) (B j)‖^2) (‖v i‖^2) := by
    simpa only [norm_inner_symm (v i)] using parseval_sq B (v i)
  have realSum := hasSum_sum (s := Finset.univ) (fun i _ => hs i)
  have hTr : (tr (A * A.adjoint)).re = ∑ i, ‖v i‖^2 := by
    have hd (x : H) : inner ℂ x ((A*A.adjoint) x) = ((∑ i, ‖inner ℂ (v i) x‖^2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simpa only [Complex.ofReal_re] using diag x
      · rw [hA]; change (inner ℂ x (A.adjoint (A x))).im = _
        rw [adjoint_inner_right,inner_self_eq_norm_sq_to_K]
        change ((Complex.ofReal ‖A x‖)^2).im = _
        rw [← Complex.ofReal_pow, Complex.ofReal_im, Complex.ofReal_im]
    simp only [tr, operatorTrace, hd]
    exact congrArg Complex.re (Complex.hasSum_ofReal.mpr realSum).tsum_eq
  rw [hTr]
  calc
    _ ≤ ∑ i, ‖u i‖*‖v i‖ := nuclear_fin A u v expansion
    _ ≤ _ := by simpa [hu,r,rankOp,V] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin r => (1:ℝ)) (fun i => ‖v i‖)
