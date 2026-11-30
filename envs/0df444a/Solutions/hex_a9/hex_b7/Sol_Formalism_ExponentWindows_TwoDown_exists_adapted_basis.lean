-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.exists_adapted_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:23:08.591463+00:00
-- url     : https://prove2.me/submissions/fed52864-1d45-4f23-bd0c-3c4c26376670

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution [IsPrincipalIdealRing O] (U : Submodule O (Fin r → O)) :
    ∃ b : Module.Basis (Fin r) O (Fin r → O), ∀ j, ∃ a : O,
      (∀ u ∈ U, b.repr u j ∈ Ideal.span {a}) ∧ a • b j ∈ U := by
  obtain ⟨n, S⟩ := U.smithNormalForm (Pi.basisFun O (Fin r))
  refine ⟨S.bM, fun j => ?_⟩
  by_cases hj : j ∈ Set.range S.f
  · obtain ⟨i, rfl⟩ := hj
    refine ⟨S.a i, fun u hu => ?_, ?_⟩
    · have h : S.bM.repr u (S.f i) = S.bN.repr (S.a i • (⟨u, hu⟩ : U)) i :=
        S.repr_apply_embedding_eq_repr_smul ⟨u, hu⟩
      rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [← S.snf i]; exact (S.bN i).2
  · refine ⟨0, fun u hu => ?_, by simp⟩
    have h : S.bM.repr u j = 0 := S.repr_eq_zero_of_notMem_range ⟨u, hu⟩ hj
    rw [h]; exact zero_mem _
end Formalism.ExponentWindows.TwoDown
