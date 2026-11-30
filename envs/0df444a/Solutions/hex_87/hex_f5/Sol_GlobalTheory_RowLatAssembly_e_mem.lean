-- Prove2me | solution 1 for GlobalTheory.RowLatAssembly.e_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:53:47.657297+00:00
-- url     : https://prove2.me/submissions/a1625d26-6a2b-4a9b-8fe6-48fd6d0bd940

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_80.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeInfIsotropicEqSumFractionalIdealSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.RowLatAssembly
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}
namespace GlobalTheory.RowLatAssembly
theorem _root_.solution (F : FlagG S r T) (a : Fin r) : F.e a ∈ F.Xa (a.val + 1) := by
  unfold FlagG.Xa
  exact Submodule.subset_span ⟨a, Nat.lt_succ_self _, rfl⟩
end GlobalTheory.RowLatAssembly
