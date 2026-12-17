-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.isIntegral_tensor_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:41:20.171331+00:00
-- url     : https://prove2.me/submissions/0e20df34-07ac-4fb5-817d-79996f65af43

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_b8.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveRootHodgeCpt
import Definitions.hex_1d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosed
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilSt
import Definitions.hex_9c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTwistOfLowers
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_2e.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeDegree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx
open scoped TensorProduct
theorem _root_.solution {O Ω₀ F : Type} [CommRing O] [Field Ω₀] [Field F] [Algebra O Ω₀] [Algebra O F]
    (hF : ∀ u : F, ∃ a : O, algebraMap O Ω₀ a ≠ 0 ∧ _root_.IsIntegral O (a • u)) :
    Algebra.IsIntegral Ω₀ (Ω₀ ⊗[O] F) := by
  constructor
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact isIntegral_zero
  | tmul x u =>
    obtain ⟨a, ha, hint⟩ := hF u
    have h1 : IsIntegral O (Algebra.TensorProduct.includeRight (R := O) (A := Ω₀) (a • u)) :=
      hint.map _
    have h2 : IsIntegral Ω₀ ((1 : Ω₀) ⊗ₜ[O] (a • u)) := h1.tower_top
    have h3 : x ⊗ₜ[O] u = (x * (algebraMap O Ω₀ a)⁻¹) • ((1 : Ω₀) ⊗ₜ[O] (a • u)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
      congr 1
      rw [Algebra.smul_def]
      field_simp
    rw [h3]
    exact h2.smul _
  | add x y hx hy => exact hx.add hy
