-- Prove2me | solution 1 for LeblSCV.Holomorphic.det_real_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:00.685155+00:00
-- url     : https://prove2.me/submissions/b62a1c84-518f-4b96-a51b-999c5be262c5

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_77.Def_LeblSCV_Holomorphic_IsHolomorphicMapOn
import Definitions.hex_64.hex_5a.Def_LeblSCV_Holomorphic_wirtinger
import Theorems.hex_b2.hex_e4.Thm_LeblSCV_Holomorphic_holomorphic_contDiff_and_wirtinger_holomorphic

set_option autoImplicit false
set_option maxHeartbeats 1000000

open LeblSCV.Holomorphic

private theorem wirtinger_eq_fderiv {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    {p : Fin n → ℂ} (hg : DifferentiableAt ℂ g p) (k : Fin n) :
    wirtinger k g p = fderiv ℂ g p (Pi.single k 1) := by
  let e : ℂ → (Fin n → ℂ) := fun t => Function.update p k (p k + t)
  have he : HasDerivAt e (Pi.single k (1 : ℂ)) 0 := by
    simpa [e, Function.comp_def] using!
      (hasDerivAt_update p k (p k)).scomp_of_eq 0
        ((hasDerivAt_id (0 : ℂ)).const_add (p k)) (by simp)
  have he0 : e 0 = p := by simp [e]
  have hge : HasDerivAt (g ∘ e) (fderiv ℂ g p (Pi.single k 1)) 0 := by
    exact hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 he he0.symm
  have hx : deriv (fun t : ℝ => g (Function.update p k (p k + (t : ℂ)))) 0 =
      fderiv ℂ g p (Pi.single k 1) := by
    simpa [Function.comp_def, e] using hge.comp_ofReal.deriv
  have hgi : HasDerivAt (fun t : ℂ => g (e (t * Complex.I)))
      (fderiv ℂ g p (Pi.single k 1) * Complex.I) 0 := by
    simpa [Function.comp_def] using
      hge.comp_of_eq 0 ((hasDerivAt_id (0 : ℂ)).mul_const Complex.I) (by simp)
  have hy : deriv (fun t : ℝ => g (Function.update p k (p k + (t : ℂ) * Complex.I))) 0 =
      fderiv ℂ g p (Pi.single k 1) * Complex.I := by
    simpa [e] using hgi.comp_ofReal.deriv
  rw [wirtinger, hx, hy]
  have hI : Complex.I * (fderiv ℂ g p (Pi.single k 1) * Complex.I) =
      - fderiv ℂ g p (Pi.single k 1) := by
    calc
      _ = (Complex.I * Complex.I) * fderiv ℂ g p (Pi.single k 1) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hI]
  ring

private theorem jacobian_of_differentiable {n : ℕ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {p : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f p) :
    ‖(Matrix.of fun (k l : Fin n) => wirtinger l (fun z => f z k) p).det‖ ^ 2 =
      LinearMap.det ((fderiv ℝ f p : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
        (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) := by
  have hm : (Matrix.of fun (k l : Fin n) => wirtinger l (fun z => f z k) p) =
      LinearMap.toMatrix' (fderiv ℂ f p).toLinearMap := by
    apply Matrix.ext
    intro k l
    rw [Matrix.of_apply, wirtinger_eq_fderiv (differentiableAt_pi.mp hf k), fderiv_apply hf k]
    rfl
  rw [hm, LinearMap.det_toMatrix', hf.fderiv_restrictScalars ℝ]
  change ‖LinearMap.det (fderiv ℂ f p).toLinearMap‖ ^ 2 =
    LinearMap.det ((fderiv ℂ f p).toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

open scoped BigOperators

private theorem complex_differentiable_of_real_and_partials {n : ℕ}
    {g : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ}
    (hgR : DifferentiableAt ℝ g p)
    (hparts : ∀ k : Fin n, DifferentiableAt ℂ
      (fun t : ℂ => g (Function.update p k (p k + t))) 0) :
    DifferentiableAt ℂ g p := by
  classical
  let S : Fin n → ℂ →L[ℂ] (Fin n → ℂ) :=
    fun k => ContinuousLinearMap.single ℂ (fun _ : Fin n => ℂ) k
  let φ : Fin n → ℂ → ℂ := fun k t => g (p + S k t)
  have hφ : ∀ k, DifferentiableAt ℂ (φ k) 0 := by
    intro k
    have heq : (fun t : ℂ => g (Function.update p k (p k + t))) = φ k := by
      funext t
      change g (Function.update p k (p k + t)) = g (p + S k t)
      congr 1
      funext j
      by_cases hj : j = k
      · subst j; simp [φ, S]
      · simp [φ, S, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    rw [← heq]
    exact hparts k
  let D : Fin n → ℂ →L[ℂ] ℂ := fun k => fderiv ℂ (φ k) 0
  let L : (Fin n → ℂ) →L[ℂ] ℂ :=
    ∑ k : Fin n, (D k).comp (ContinuousLinearMap.proj k)
  have hcoord (k : Fin n) :
      (fderiv ℝ g p).comp ((S k).restrictScalars ℝ) = (D k).restrictScalars ℝ := by
    have he : HasFDerivAt (fun t : ℂ => p + S k t) (S k) 0 :=
      (S k).hasFDerivAt.const_add p
    have hgRp : HasFDerivAt g (fderiv ℝ g p) (p + S k 0) := by
      simpa using hgR.hasFDerivAt
    exact (hgRp.comp 0 (he.restrictScalars ℝ)).unique
      ((hφ k).hasFDerivAt.restrictScalars ℝ)
  have hL : L.restrictScalars ℝ = fderiv ℝ g p := by
    apply ContinuousLinearMap.ext
    intro v
    change L v = (fderiv ℝ g p) v
    simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    calc
      ∑ k : Fin n, D k (v k) = ∑ k : Fin n, (fderiv ℝ g p) (S k (v k)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact (congrArg (fun F : ℂ →L[ℝ] ℂ => F (v k)) (hcoord k)).symm
      _ = (fderiv ℝ g p) v := by
        rw [← map_sum]
        congr 1
        change ∑ k : Fin n, Pi.single k (v k) = v
        funext j
        simp
  exact (differentiableAt_iff_restrictScalars ℝ hgR).2 ⟨L, hL⟩

theorem solution {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : IsHolomorphicMapOn f U)
    {p : Fin n → ℂ} (hp : p ∈ U) :
    ‖(Matrix.of fun (k l : Fin n) => wirtinger l (fun z => f z k) p).det‖ ^ 2 =
      LinearMap.det ((fderiv ℝ f p : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
        (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) := by
  apply jacobian_of_differentiable
  apply differentiableAt_pi.mpr
  intro k
  apply complex_differentiable_of_real_and_partials
  · exact ((holomorphic_contDiff_and_wirtinger_holomorphic hU (hf k)).1.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hp)
  · exact (hf k).2 p hp
