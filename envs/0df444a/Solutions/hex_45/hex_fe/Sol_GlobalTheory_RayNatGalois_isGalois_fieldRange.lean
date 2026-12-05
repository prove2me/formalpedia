-- Prove2me | solution 1 for GlobalTheory.RayNatGalois.isGalois_fieldRange
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:52:06.584056+00:00
-- url     : https://prove2.me/submissions/03e99512-6846-4143-8b08-861e27cefba6

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_ba.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsGaloisOfIsRayFieldTop
import Definitions.hex_77.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaloisRatComplexImageRayClassField
import Theorems.hex_b8.hex_43.Thm_GlobalTheory_RayNatGalois_isGalois_of_isRay_nat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.Published GlobalTheory.RayTopGalois GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.RayNatGalois
theorem solution : ∀ {K H : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field H] [NumberField H]
    [Algebra K H] [IsAbelianGalois K H] {n : ℕ}, n ≠ 0 → GlobalTheory.FieldSize.IsRay H (Ideal.span {(n : 𝓞 K)}) →
    ∀ j : H →+* ℂ, IsGalois ℚ j.toRatAlgHom.fieldRange := by
  intro K H _ _ _ _ _ _ _ n hn h j
  have : IsGalois ℚ H := isGalois_of_isRay_nat ℚ hn h
  exact IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField j.toRatAlgHom)
