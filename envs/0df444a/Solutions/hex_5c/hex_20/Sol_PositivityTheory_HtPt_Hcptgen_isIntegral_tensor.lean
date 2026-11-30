-- Prove2me | solution 1 for PositivityTheory.HtPt.Hcptgen.isIntegral_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:37:11.901131+00:00
-- url     : https://prove2.me/submissions/72d0f132-0a87-479a-b79c-2ffe4c5dbfc0

import Mathlib
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_57.hex_20.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HcptgenGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Hcptgen
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open scoped TensorProduct
namespace PositivityTheory.HtPt.Hcptgen
theorem _root_.solution {O Ω₀ F : Type} [CommRing O] [Field Ω₀] [CharZero Ω₀] [Field F] [Algebra O Ω₀]
    [Algebra O F] (hF : ∀ u : F, IsAlgebraic ℤ u) : Algebra.IsIntegral Ω₀ (Ω₀ ⊗[O] F) := by
  have h1 : ∀ u : F, _root_.IsIntegral Ω₀ ((1 : Ω₀) ⊗ₜ[O] u) := by
    intro u
    obtain ⟨a, ha, hi⟩ := (hF u).exists_integral_multiple
    have h2 : _root_.IsIntegral ℤ ((1 : Ω₀) ⊗ₜ[O] (a • u)) :=
      hi.map_of_comp_eq (RingHom.id ℤ) (Algebra.TensorProduct.includeRight : F →ₐ[O] Ω₀ ⊗[O] F).toRingHom
        (Subsingleton.elim _ _)
    have h3 : _root_.IsIntegral Ω₀ ((1 : Ω₀) ⊗ₜ[O] (a • u)) :=
      h2.map_of_comp_eq (Int.castRingHom Ω₀) (RingHom.id _) (Subsingleton.elim _ _)
    have ha' : (a : Ω₀) ≠ 0 := Int.cast_ne_zero.2 ha
    have e : (1 : Ω₀) ⊗ₜ[O] u = (a : Ω₀)⁻¹ • ((1 : Ω₀) ⊗ₜ[O] (a • u)) := by
      rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul Ω₀, smul_smul, inv_mul_cancel₀ ha', one_smul]
    rw [e]
    exact h3.smul _
  refine ⟨fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => exact isIntegral_zero
  | tmul a u =>
    have e : a ⊗ₜ[O] u = a • ((1 : Ω₀) ⊗ₜ[O] u) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
    rw [e]
    exact (h1 u).smul a
  | add x y hx hy => exact hx.add hy
end PositivityTheory.HtPt.Hcptgen
