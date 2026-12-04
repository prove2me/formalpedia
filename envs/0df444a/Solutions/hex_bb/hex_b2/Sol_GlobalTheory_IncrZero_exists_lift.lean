-- Prove2me | solution 1 for GlobalTheory.IncrZero.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:21:11.156034+00:00
-- url     : https://prove2.me/submissions/083156a8-b109-4f36-a106-201b3edffdaa

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IncrZero
open Formalism.L2.Pj LaurentPolynomial
variable {K : Type} [Field K]
namespace GlobalTheory.IncrZero
theorem _root_.solution {S A B : Type} [CommRing S] [Algebra K S] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (χ : B →ₐ[K] S) (hχ : Function.Injective χ) (φ : A →ₐ[K] S) (h : ∀ a, φ a ∈ χ.range) :
    ∃ k : A →ₐ[K] B, ∀ a, χ (k a) = φ a := by
  refine ⟨(AlgEquiv.ofInjective χ hχ).symm.toAlgHom.comp (φ.codRestrict χ.range h), fun a => ?_⟩
  have e := AlgEquiv.ofInjective_apply χ hχ ((AlgEquiv.ofInjective χ hχ).symm (φ.codRestrict χ.range h a))
  rw [AlgEquiv.apply_symm_apply] at e
  exact e.symm
end GlobalTheory.IncrZero
