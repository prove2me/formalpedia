-- Prove2me | solution 1 for GlobalTheory.IndLineGL.isGLIndMap_proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:42.690601+00:00
-- url     : https://prove2.me/submissions/cf044a16-3945-43b0-9ba9-49cb9e4779e9

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_b2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomLeviTgtBound
import Theorems.hex_05.hex_87.Thm_GlobalTheory_IndLineGL_evalOne_mk
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL
theorem _root_.solution (n m : ℕ) (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n) (P P₁ : Type)
    [AddCommGroup P] [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁] (π : Representation ℂ (GL (Fin n) k) P)
    (σ₁ : Representation ℂ (GL (Fin m) k) P₁) (ξ₁ ξ₂ : kˣ →* ℂˣ)
    (hJ : HomLeOne (jacU e π) (leviTgt σ₁ ξ₁ ξ₂))
    (A A' : P →ₗ[ℂ] (GL (Fin n) k → P₁)) (hA : IsGLIndMap e π σ₁ ξ₁ ξ₂ A)
    (hA' : IsGLIndMap e π σ₁ ξ₁ ξ₂ A') : A = 0 ∨ ∃ c : ℂ, A' = c • A := by
  have key : ∀ (B : P →ₗ[ℂ] (GL (Fin n) k → P₁)) (hB : IsGLIndMap e π σ₁ ξ₁ ξ₂ B) x h,
      B x h = (evalOne e hB).toLinearMap (Submodule.Quotient.mk (π h x)) := by
    intro B hB x h
    rw [evalOne_mk, hB.right, one_mul]
  rcases hJ (evalOne e hA) (evalOne e hA') with h0 | ⟨c, hc⟩
  · left
    refine LinearMap.ext fun x => funext fun h => ?_
    rw [key A hA, h0]
    rfl
  · right
    refine ⟨c, LinearMap.ext fun x => funext fun h => ?_⟩
    rw [key A' hA', hc, LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, key A hA]
end GlobalTheory.IndLineGL
