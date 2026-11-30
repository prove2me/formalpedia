-- Prove2me | solution 1 for GlobalTheory.BlockReps.finite_wts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:43:53.905795+00:00
-- url     : https://prove2.me/submissions/7e94db41-af18-4fd5-bca6-c99e7a466606

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_68.hex_7b.Thm_GlobalTheory_BlockReps_wt_indep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
namespace GlobalTheory.BlockReps
theorem _root_.solution (W : Submodule ℂ V) [FiniteDimensional ℂ W] :
    {μ | W ⊓ wtSub act μ ≠ ⊥}.Finite := by
  have hi : iSupIndep fun μ => (wtSub act μ).comap W.subtype := by
    intro ν
    rw [Submodule.disjoint_def]
    intro y hy hz
    have hle : (⨆ j, ⨆ (_ : j ≠ ν), (wtSub act j).comap W.subtype) ≤
        (⨆ j, ⨆ (_ : j ≠ ν), wtSub act j).comap W.subtype :=
      iSup₂_le fun j hj => Submodule.comap_mono
        (le_iSup₂_of_le (f := fun j (_ : j ≠ ν) => wtSub act j) j hj le_rfl)
    exact Subtype.ext (Submodule.disjoint_def.1 (wt_indep (act := act) ν) (y : V) hy (hle hz))
  refine (WellFoundedGT.finite_ne_bot_of_iSupIndep hi).subset fun μ hμ => ?_
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1 hμ
  exact (Submodule.ne_bot_iff _).2 ⟨⟨x, hx.1⟩, hx.2, fun h => h0 (congrArg Subtype.val h)⟩
end GlobalTheory.BlockReps
