-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.gram_of_sesq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:50:26.697161+00:00
-- url     : https://prove2.me/submissions/cc3a403d-1841-4749-8712-5bb0dba1c3d3

import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (U : Submodule ℂ V) (β : V → V → ℂ)
    (hS : P5.SesqOn U β) (hN : P5.NonnegOn U β) {α : Type} (v : α → V) (hv : ∀ p, v p ∈ U) (Z : Finset α) :
    TB.PSDOn Z (fun p q => β (v p) (v q))  := by
  classical
  have h0 : ∀ y ∈ U, β y 0 = 0 ∧ β 0 y = 0 := by
    intro y hy
    obtain ⟨a1, a2⟩ := hS 0 U.zero_mem 0 U.zero_mem y hy 1
    simp only [zero_add, one_smul, smul_zero, map_one, one_mul] at a1 a2
    exact ⟨by linear_combination (-1 : ℂ) * a2, by linear_combination (-1 : ℂ) * a1⟩
  have hadd1 : ∀ x ∈ U, ∀ x' ∈ U, ∀ y ∈ U, β (x + x') y = β x y + β x' y := by
    intro x hx x' hx' y hy
    simpa using (hS x hx x' hx' y hy 1).1
  have hsm1 : ∀ x ∈ U, ∀ y ∈ U, ∀ a : ℂ, β (a • x) y = a * β x y := by
    intro x hx y hy a
    have := (hS 0 U.zero_mem x hx y hy a).1
    simpa [(h0 y hy).2] using this
  have hadd2 : ∀ y ∈ U, ∀ x ∈ U, ∀ x' ∈ U, β y (x + x') = β y x + β y x' := by
    intro y hy x hx x' hx'
    simpa using (hS x hx x' hx' y hy 1).2
  have hsm2 : ∀ y ∈ U, ∀ x ∈ U, ∀ a : ℂ, β y (a • x) = (starRingEnd ℂ) a * β y x := by
    intro y hy x hx a
    have := (hS 0 U.zero_mem x hx y hy a).2
    simpa [(h0 y hy).1] using this
  have hq : ∀ z ∈ U, (β z z).im = 0 := fun z hz => (Complex.nonneg_iff.1 (hN z hz)).2.symm
  have hexp : ∀ x ∈ U, ∀ y ∈ U, ∀ a : ℂ, β (x + a • y) (x + a • y) =
      β x x + (starRingEnd ℂ) a * β x y + a * β y x + a * (starRingEnd ℂ) a * β y y := by
    intro x hx y hy a
    have hay : a • y ∈ U := U.smul_mem a hy
    have hT : x + a • y ∈ U := U.add_mem hx hay
    rw [hadd1 x hx (a • y) hay _ hT, hsm1 y hy _ hT a, hadd2 x hx x hx (a • y) hay, hsm2 x hx y hy a,
      hadd2 y hy x hx (a • y) hay, hsm2 y hy y hy a]
    ring
  have hherm : ∀ x ∈ U, ∀ y ∈ U, β y x = (starRingEnd ℂ) (β x y) := by
    intro x hx y hy
    have e1 := hq (x + (1 : ℂ) • y) (U.add_mem hx (U.smul_mem _ hy))
    have e2 := hq (x + Complex.I • y) (U.add_mem hx (U.smul_mem _ hy))
    rw [hexp x hx y hy] at e1 e2
    have p := hq x hx
    have q := hq y hy
    simp [Complex.add_im, Complex.mul_im, p, q] at e1 e2
    apply Complex.ext
    · simp; linarith
    · simp; linarith
  have hsum1 : ∀ (s : Finset ↥Z) (a : ↥Z → ℂ) (y : V), y ∈ U →
      β (∑ i ∈ s, a i • v i) y = ∑ i ∈ s, a i * β (v i) y := by
    intro s a y hy
    induction s using Finset.induction_on with
    | empty => simp [(h0 y hy).2]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, hadd1 _ (U.smul_mem _ (hv _)) _
        (U.sum_mem fun i _ => U.smul_mem _ (hv _)) y hy, hsm1 _ (hv _) y hy, ih]
  have hsum2 : ∀ (s : Finset ↥Z) (a : ↥Z → ℂ) (y : V), y ∈ U →
      β y (∑ i ∈ s, a i • v i) = ∑ i ∈ s, (starRingEnd ℂ) (a i) * β y (v i) := by
    intro s a y hy
    induction s using Finset.induction_on with
    | empty => simp [(h0 y hy).1]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, hadd2 y hy _ (U.smul_mem _ (hv _)) _
        (U.sum_mem fun i _ => U.smul_mem _ (hv _)), hsm2 y hy _ (hv _), ih]
  show (Matrix.of fun x y : ↥Z => β (v ↑x) (v ↑y)).PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hherm (v i) (hv _) (v j) (hv _)]
    simp
  · intro x
    have hwU : (∑ i : ↥Z, (starRingEnd ℂ) (x i) • v i) ∈ U := U.sum_mem fun i _ => U.smul_mem _ (hv _)
    have hw := hN _ hwU
    have : star x ⬝ᵥ (Matrix.of fun x y : ↥Z => β (v ↑x) (v ↑y)).mulVec x =
        β (∑ i : ↥Z, (starRingEnd ℂ) (x i) • v i) (∑ i : ↥Z, (starRingEnd ℂ) (x i) • v i) := by
      rw [hsum1 _ _ _ hwU]
      simp only [hsum2 _ _ _ (hv _), dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [starRingEnd_apply, star_star, Pi.star_apply]
      ring
    rw [this]; exact hw

