-- Prove2me | solution 1 for Kyprianou.Ch06.complexExponentEqOfLaplaceRealAxis
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:14:49.29927+00:00
-- url     : https://prove2.me/submissions/5788466e-2964-4560-8334-1d22920f2f5e

import Theorems.hex_4f.hex_56.Thm_Kyprianou_Ch06_finiteMeasureNonnegativeLaplaceRegular
import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Identify complex exponents from real Laplace laws of finite nonnegative marginals. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (M : NNReal → Measure Omega) (Y : NNReal → Omega → ℝ)
    (hM : ∀ t, IsFiniteMeasure (M t))
    (hY : ∀ t, AEMeasurable (Y t) (M t))
    (hNonneg : ∀ t, ∀ᵐ w ∂M t, 0 ≤ Y t w)
    (f g : ℂ → ℂ)
    (hLaw : ∀ (t : NNReal) (z : ℂ), 0 ≤ z.re →
      (∫ w, Complex.exp (-z * (Y t w : ℂ)) ∂M t) =
        Complex.exp (-((t:ℝ):ℂ) * f z))
    (hRegular : ∀ t : NNReal, DiffContOnCl ℂ
      (fun z => Complex.exp (-((t:ℝ):ℂ) * g z)) {z : ℂ | 0 < z.re})
    (hReal : ∀ q : ℝ, 0 < q → f (q:ℂ) = g (q:ℂ)) :
    ∀ z : ℂ, 0 ≤ z.re → f z = g z := by
  intro z hz
  have he (t : NNReal) :
      Complex.exp (-((t:ℝ):ℂ) * f z) = Complex.exp (-((t:ℝ):ℂ) * g z) := by
    let _ : IsFiniteMeasure (M t) := hM t
    have hr := Kyprianou.Ch06.finiteMeasureNonnegativeLaplaceRegular
      (M t) (Y t) (hY t) (hNonneg t)
    have heq := Kyprianou.Ch06.closedRightHalfPlaneIdentity
      (fun u => ∫ w, Complex.exp (-u * (Y t w : ℂ)) ∂M t)
      (fun u => Complex.exp (-((t:ℝ):ℂ) * g u)) hr (hRegular t) (by
        intro q hq
        rw [hLaw t (q:ℂ) (by simpa using hq.le), hReal q hq]) z hz
    rwa [hLaw t z hz] at heq
  let a := f z
  let b := g z
  let A : ℂ → ℂ := fun u => Complex.exp (-u*a)
  let B : ℂ → ℂ := fun u => Complex.exp (-u*b)
  have hA (u : ℂ) : HasDerivAt A (Complex.exp (-u*a)*(-a)) u := by
    dsimp [A]
    simpa using (((hasDerivAt_id u).neg.mul_const a).cexp)
  have hB (u : ℂ) : HasDerivAt B (Complex.exp (-u*b)*(-b)) u := by
    dsimp [B]
    simpa using (((hasDerivAt_id u).neg.mul_const b).cexp)
  have hAc : Differentiable ℂ A := fun u => (hA u).differentiableAt
  have hBc : Differentiable ℂ B := fun u => (hB u).differentiableAt
  have hAll := Kyprianou.Ch06.closedRightHalfPlaneIdentity A B
    ⟨fun u _ => (hA u).differentiableAt.differentiableWithinAt,
      hAc.continuous.continuousOn⟩
    ⟨fun u _ => (hB u).differentiableAt.differentiableWithinAt,
      hBc.continuous.continuousOn⟩
    (by
      intro q hq
      simpa [A,B,a,b,Real.coe_toNNReal _ hq.le] using he q.toNNReal)
  have hEq : A =ᶠ[nhds (1:ℂ)] B := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by simp)] with u hu
    exact hAll u (le_of_lt hu)
  have hD := (hA 1).congr_of_eventuallyEq hEq.symm
  have hDeriv := hD.unique (hB 1)
  have hVal := hAll 1 (by simp)
  change Complex.exp (-(1:ℂ)*a) = Complex.exp (-(1:ℂ)*b) at hVal
  rw [hVal] at hDeriv
  have hn : Complex.exp (-(1:ℂ)*b) ≠ 0 := Complex.exp_ne_zero _
  have hab := mul_left_cancel₀ hn hDeriv
  exact neg_injective hab
