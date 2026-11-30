-- Prove2me | solution 1 for UpperTheory.Reformulated.B.StationaryPhaseModel.matIrr_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:33:11.078892+00:00
-- url     : https://prove2.me/submissions/baa617de-1578-49de-853c-22f1bbdf0c0c

import Mathlib
import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_29.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerMore
import Definitions.hex_a1.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StationaryPhaseModel
import Theorems.hex_64.hex_13.Thm_UpperTheory_Reformulated_B_G5_matIrr_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.StationaryPhaseModel
theorem _root_.solution :
    ∀ {Γ k : Type} [inst : Group Γ] [inst_1 : Field k] {n : ℕ} {U : Subgroup Γ} {a a' : Γ → Matrix (Fin n) (Fin n) k},
      UpperTheory.V.U3.MatIrr U a →
        ∀ (h : GL (Fin n) k),
          (∀ g ∈ U, a' g = (↑h : Matrix (Fin n) (Fin n) k) * a g * (↑h⁻¹ : Matrix (Fin n) (Fin n) k)) →
            UpperTheory.V.U3.MatIrr U a' := by
  intro Γ k _ _ n U a a' hirr h hconj
  refine UpperTheory.Reformulated.B.G5.matIrr_conj h (fun g hg => ?_) hirr
  rw [hconj g hg, mul_assoc, mul_assoc, Units.inv_mul, mul_one, ← mul_assoc, Units.inv_mul, one_mul]
end UpperTheory.Reformulated.B.StationaryPhaseModel
