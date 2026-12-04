-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_cmCurve_toEll_of_j_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:30.731212+00:00
-- url     : https://prove2.me/submissions/7ade4d86-aa64-4450-bb0a-f07045f6c50b

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
import Theorems.hex_19.hex_31.Thm_GroundTheory_Global_Elliptic_ELL_j_toEll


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
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField Polynomial
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
omit [Algebra K ℂ]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (x : ELL K) (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (hW : W.j = ELL.j x) :
    ∃ h : Nonempty (isogEnd W ≃+* 𝓞 K), (⟨W, h⟩ : CMCurve K).toEll = x := by
  classical
  obtain ⟨E, rfl⟩ := ELL.exists_eq x
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq E.curve W (by rw [hW, ELL.j_toEll])
  refine ⟨⟨(vcEndEquiv C hC).symm.trans E.endIso.some⟩, ?_⟩
  exact (CMCurve.toEll_eq_iff _ _).2 ⟨C⁻¹, inv_smul_eq_of_smul_eq C hC⟩
end GroundTheory.Global.Elliptic
