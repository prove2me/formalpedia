-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.detPow_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:24:05.872894+00:00
-- url     : https://prove2.me/submissions/6a86f545-55f8-41e0-b148-8bca28b59994

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_c3.hex_8b.Thm_GroundTheory_Automorphic_GJStandardL_absDet_of_mem_integralGL
import Theorems.hex_21.hex_48.Thm_GroundTheory_Automorphic_GJStandardL_detModule_eq
import Theorems.hex_ee.hex_62.Thm_GroundTheory_Automorphic_GJStandardL_finite_setOf_not_mem
import Theorems.hex_63.hex_7b.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_of_mem_integralGL
import Theorems.hex_d4.hex_66.Thm_GroundTheory_Automorphic_GodementSection_ofReal_prod_cpow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (g : AdelicGLn.AdelicGL K n) (s : ℂ) :
    GJGlobal.detPow g s = archDetPow (archComp K n g) s * ∏ᶠ v, detPow (localComp n v g) s := by
  set T := (finite_setOf_not_mem g).toFinset with hT
  have hsub : ∀ v ∉ T, localComp n v g ∈ integralGL (v.adicCompletion K) n := fun v hv ↦ by
    by_contra h
    exact hv ((finite_setOf_not_mem g).mem_toFinset.2 h)
  have h1 : ∏ᶠ v, absDet (localComp n v g) = ∏ v ∈ T, absDet (localComp n v g) :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
      by_contra hvT
      exact hv (absDet_of_mem_integralGL (hsub v hvT))
  have h2 : ∏ᶠ v, detPow (localComp n v g) s = ∏ v ∈ T, detPow (localComp n v g) s :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
      by_contra hvT
      exact hv (detPow_of_mem_integralGL (hsub v hvT) s)
  have hA : 0 ≤ archAbsDet (archComp K n g) :=
    Finset.prod_nonneg fun w _ ↦ pow_nonneg (norm_nonneg _) _
  have hB : ∀ v, 0 ≤ absDet (localComp n v g) := fun v ↦ NNReal.coe_nonneg _
  rw [GJGlobal.detPow, detModule_eq, h1, h2, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hA (Finset.prod_nonneg fun v _ ↦ hB v),
    GodementSection.ofReal_prod_cpow T _ hB]
  rfl
