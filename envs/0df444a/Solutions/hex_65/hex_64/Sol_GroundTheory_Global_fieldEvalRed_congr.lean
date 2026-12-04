-- Prove2me | solution 1 for GroundTheory.Global.fieldEvalRed_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:09:24.116619+00:00
-- url     : https://prove2.me/submissions/e06fba87-fed2-4763-b3a5-3415426805ba

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
import Theorems.hex_2e.hex_14.Thm_GroundTheory_Global_fieldEvalRed_algebraMap
import Theorems.hex_46.hex_eb.Thm_GroundTheory_Global_fieldEvalRed_genX
import Theorems.hex_b0.hex_2b.Thm_GroundTheory_Global_fieldEvalRed_genY
import Theorems.hex_6a.hex_f6.Thm_GroundTheory_Global_ringHom_ext_functionField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
omit [IsFractionRing 𝒪 K]
namespace GroundTheory.Global
theorem _root_.solution {Λ : Type*} [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    (j : 𝒪 →+* Λ) [IsLocalHom j] {x₁ y₁ x₂ y₂ : Λ} (hxy₁ : (W.map j).toAffine.Equation x₁ y₁)
    (hxy₂ : (W.map j).toAffine.Equation x₂ y₂)
    (hx₁ : Function.Injective (eval₂RingHom (ResidueField.map j) (residue Λ x₁)))
    (hx₂ : Function.Injective (eval₂RingHom (ResidueField.map j) (residue Λ x₂)))
    (ex : residue Λ x₁ = residue Λ x₂) (ey : residue Λ y₁ = residue Λ y₂) :
    fieldEvalRed W j hxy₁ hx₁ = fieldEvalRed W j hxy₂ hx₂ := by
  apply ringHom_ext_functionField
  · intro c; rw [fieldEvalRed_algebraMap, fieldEvalRed_algebraMap]
  · rw [fieldEvalRed_genX, fieldEvalRed_genX, ex]
  · rw [fieldEvalRed_genY, fieldEvalRed_genY, ey]
end GroundTheory.Global
