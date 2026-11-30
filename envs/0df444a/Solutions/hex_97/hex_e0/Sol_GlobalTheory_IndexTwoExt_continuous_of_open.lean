-- Prove2me | solution 1 for GlobalTheory.IndexTwoExt.continuous_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:17:06.408011+00:00
-- url     : https://prove2.me/submissions/195bcda7-3a75-43ee-81ce-78a5a53d4d5a

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExtensionRepIndexTwoOfTraceInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IndexTwoExt
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
namespace GlobalTheory.IndexTwoExt
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] (H : Subgroup Γ) (hH : IsOpen (H : Set Γ))
    (ρ : Γ →* G) (r : H →* G) (hr : Continuous r) (h : ∀ x : H, ρ x = r x) : Continuous ρ := by
  apply continuous_of_continuousAt_one
  have e : (ρ : Γ → G) ∘ (Subtype.val : H → Γ) = r := funext h
  have := (hH.isOpenEmbedding_subtypeVal.continuousAt_iff (g := (ρ : Γ → G)) (x := (1 : H))).mp
    (by
      show ContinuousAt ((ρ : Γ → G) ∘ (Subtype.val : H → Γ)) 1
      rw [e]; exact hr.continuousAt)
  exact this
end GlobalTheory.IndexTwoExt
