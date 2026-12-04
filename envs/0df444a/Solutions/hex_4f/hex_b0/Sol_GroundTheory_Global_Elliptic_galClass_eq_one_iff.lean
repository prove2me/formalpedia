-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.galClass_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:15:44.787605+00:00
-- url     : https://prove2.me/submissions/44076e57-d964-416b-b481-ddcff0b6ef65

import Mathlib
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
import Definitions.hex_38.hex_f3.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityClass
import Theorems.hex_80.hex_4e.Thm_GroundTheory_Global_Elliptic_ellMulAction_one_smul
import Theorems.hex_70.hex_f2.Thm_GroundTheory_Global_Elliptic_apply_j_eq_j_galClass_smul
import Theorems.hex_78.hex_12.Thm_GroundTheory_Global_Elliptic_ELL_j_injective
import Theorems.hex_4e.hex_45.Thm_GroundTheory_Global_Elliptic_ell_smul_eq_self_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ₀ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (σ : ℂ ≃+* ℂ) (hσ : ∀ k : K, σ (σ₀ k) = σ₀ k) (x : ELL K) :
    galClass σ₀ hK σ = 1 ↔ σ (ELL.j x) = ELL.j x := by
  rw [apply_j_eq_j_galClass_smul σ₀ hK σ hσ]
  constructor
  · intro h
    rw [h, ellMulAction_one_smul]
  · intro h
    exact (ell_smul_eq_self_iff σ₀ hK _ x).1 (ELL.j_injective h)
end GroundTheory.Global.Elliptic
