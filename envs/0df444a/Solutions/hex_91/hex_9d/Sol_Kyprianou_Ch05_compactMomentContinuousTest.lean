-- Prove2me | solution 1 for Kyprianou.Ch05.compactMomentContinuousTest
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:02:02.01807+00:00
-- url     : https://prove2.me/submissions/1b07e737-e69c-4631-8101-967b7c694409

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_c6.hex_8c.Thm_Kyprianou_Ch05_compactPolynomialMomentData
import Theorems.hex_f3.hex_2c.Thm_Kyprianou_Ch05_compactContinuousIntegrable
import Theorems.hex_31.hex_ca.Thm_Kyprianou_Ch05_compactUniformIntegralError
import Theorems.hex_05.hex_2d.Thm_Kyprianou_Ch05_compactApproximationSqueeze
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- The Weierstrass theorem and the zeroth moment give continuous-test convergence. -/
theorem solution
    {I : Type} (l : Filter I) (N : I → Measure Real) (R : Measure Real)
    (hfin : ∀ i, N i univ ≠ ⊤) (hfinR : R univ ≠ ⊤)
    (hs : ∀ i, ∀ᵐ z ∂(N i), z ∈ Icc (0 : Real) 1)
    (hsR : ∀ᵐ z ∂ R, z ∈ Icc (0 : Real) 1)
    (hi : ∀ (i : I) (n : Nat), Integrable (fun z : Real => z^n) (N i))
    (hiR : ∀ n : Nat, Integrable (fun z : Real => z^n) R)
    (hmom : ∀ n : Nat, Tendsto (fun i => ∫ z : Real, z^n ∂(N i)) l
      (nhds (∫ z : Real, z^n ∂ R))) :
    ∀ f : Real → Real, Continuous f → Tendsto
      (fun i => ∫ z, f z ∂(N i)) l (nhds (∫ z, f z ∂ R)) := by
  letI (i : I) : IsFiniteMeasure (N i) := ⟨lt_top_iff_ne_top.mpr (hfin i)⟩
  letI : IsFiniteMeasure R := ⟨lt_top_iff_ne_top.mpr hfinR⟩
  intro f hf
  have hfN (i : I) := compactContinuousIntegrable (N i) (hs i) (hi i) f hf
  have hfR := compactContinuousIntegrable R hsR hiR f hf
  have hmass : Tendsto (fun i => (N i).real univ) l (nhds (R.real univ)) := by
    simpa [pow_zero, integral_const] using hmom 0
  have hb : ∀ᶠ i in l, (N i).real univ < R.real univ + 1 :=
    hmass.eventually (gt_mem_nhds (by linarith))

  apply compactApproximationSqueeze l
  intro ε hε
  let δ := ε / (R.real univ + 1)
  have hr : 0 ≤ R.real univ := ENNReal.toReal_nonneg
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hd
  obtain ⟨hpN,hpR,hconv⟩ := compactPolynomialMomentData l N R hi hiR hmom p
  have he (z : Real) (hz : z ∈ Icc 0 1) : |f z - p.eval z| ≤ δ := by
    rw [abs_sub_comm]
    exact (hp z hz).le
  have hδ : δ * (R.real univ + 1) = ε := by dsimp [δ]; field_simp
  refine ⟨_,_,hconv,?_,?_⟩
  · filter_upwards [hb] with i hbi
    exact (compactUniformIntegralError (N i) (hs i) f _ (hfN i) (hpN i) δ he).trans
      (hδ ▸ mul_le_mul_of_nonneg_left hbi.le hd.le)
  · exact (compactUniformIntegralError R hsR f _ hfR hpR δ he).trans
      (hδ ▸ mul_le_mul_of_nonneg_left (by linarith) hd.le)
