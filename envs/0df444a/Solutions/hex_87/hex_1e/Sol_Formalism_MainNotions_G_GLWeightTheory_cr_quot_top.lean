-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.cr_quot_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:17:35.357385+00:00
-- url     : https://prove2.me/submissions/263430c0-4959-444a-b19a-4594e830f1e8

import Definitions.hex_4e.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicComponentLeLowerWeights
import Definitions.hex_a5.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrAevalStable
import Definitions.hex_a5.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirIsotypicNoHigherWeight
import Theorems.hex_a3.hex_59.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_quot_wt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (E : GLOps n K V) (Z : Submodule K V) (hZ : IsStableUnderOperators E Z)
    (hT : (⨆ ν, weightSp E ν) = ⊤) : (⊤ : Submodule K (V ⧸ Z)) ≤ ⨆ ν, weightSp (cr_quot E Z hZ) ν := by
  intro y _
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Z y
  have hx : x ∈ ⨆ ν, weightSp E ν := by rw [hT]; exact Submodule.mem_top
  have h1 : Z.mkQ x ∈ Submodule.map Z.mkQ (⨆ ν, weightSp E ν) := Submodule.mem_map_of_mem hx
  rw [Submodule.map_iSup] at h1
  have hle : (⨆ ν, Submodule.map Z.mkQ (weightSp E ν)) ≤ ⨆ ν, weightSp (cr_quot E Z hZ) ν := by
    refine iSup_mono fun ν => ?_
    rintro _ ⟨w, hw, rfl⟩
    exact cr_quot_wt E Z hZ ν w hw
  exact hle h1
end Formalism.MainNotions.G.GLWeightTheory
