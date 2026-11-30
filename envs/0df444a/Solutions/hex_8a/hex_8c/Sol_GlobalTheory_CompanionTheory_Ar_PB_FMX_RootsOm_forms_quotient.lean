-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm.forms_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:18.998124+00:00
-- url     : https://prove2.me/submissions/26890158-9652-413d-a709-2adf7fc2f3bc

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_19.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLocalTwistTrivializationStatement
import Definitions.hex_44.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsReversedTriangularFrameChangeStatement
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTriangularRegularFrameChangeStatement
import Definitions.hex_25.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacGMatEqOne
import Definitions.hex_ec.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptBasesLinearIndependentSpan
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_c5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 4000000
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
theorem _root_.solution {Ω Φ : Type} [Field Ω] [Field Φ] (i : Ω →+* Φ) (R₀ : Subring Ω) (R : Subring Φ)
    (hi : ∀ a ∈ R₀, i a ∈ R) {n r : ℕ} (A : Matrix (Fin n) (Fin r) Ω) (T : Matrix (Fin r) (Fin r) Ω)
    (C₀ : Matrix (Fin r) (Fin n) Ω) (t : Ω) (u U R₂ R₂' : Matrix (Fin r) (Fin r) Φ)
    (hreg : ∀ a b, (A * T) a b / t ∈ R₀) (hC₀ : ∀ a b, C₀ a b ∈ R₀)
    (hinv : ∀ a b, ∑ k, C₀ a k * ((A * T) k b / t) = if a = b then 1 else 0)
    (h2 : ∀ a b, R₂ a b ∈ R) (h2' : ∀ a b, R₂' a b ∈ R) (h1 : R₂ * R₂' = 1) (hu : u * U = T.map i * R₂) :
    ∃ C : Matrix (Fin r) (Fin n) Φ, (∀ a b, (A.map i * u * U) a b / i t ∈ R) ∧ (∀ a b, C a b ∈ R) ∧
      ∀ a b, ∑ k, C a k * ((A.map i * u * U) k b / i t) = if a = b then 1 else 0 := by
  classical
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : Matrix (Fin n) (Fin r) Ω, Y₀ = Matrix.of fun k b => (A * T) k b / t := ⟨_, rfl⟩
  have hCY : C₀ * Y₀ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, hY₀]
    exact hinv a b
  have hX : ∀ a b, (A.map i * u * U) a b / i t = (Y₀.map i * R₂) a b := by
    intro a b
    rw [Matrix.mul_assoc, hu, ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.map_apply, Matrix.map_apply, hY₀, Matrix.of_apply, map_div₀, div_mul_eq_mul_div]
  have hR : R₂' * R₂ = 1 := by
    rw [← Matrix.inv_eq_right_inv h1]
    exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse h1)
  refine ⟨R₂' * C₀.map i, ?_, ?_, ?_⟩
  · intro a b
    rw [hX, Matrix.mul_apply]
    refine R.sum_mem fun k _ => R.mul_mem ?_ (h2 k b)
    rw [Matrix.map_apply, hY₀, Matrix.of_apply]
    exact hi _ (hreg a k)
  · intro a b
    rw [Matrix.mul_apply]
    exact R.sum_mem fun k _ => R.mul_mem (h2' a k) (hi _ (hC₀ k b))
  · intro a b
    simp_rw [hX]
    have e : (R₂' * C₀.map i) * (Y₀.map i * R₂) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (C₀.map i), ← Matrix.map_mul, hCY,
        Matrix.map_one _ (map_zero i) (map_one i), Matrix.one_mul, hR]
    have e2 := congrFun (congrFun e a) b
    rwa [Matrix.mul_apply, Matrix.one_apply] at e2
end GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
