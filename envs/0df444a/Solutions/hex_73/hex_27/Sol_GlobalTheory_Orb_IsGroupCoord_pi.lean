-- Prove2me | solution 1 for GlobalTheory.Orb.IsGroupCoord.pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:57:13.634164+00:00
-- url     : https://prove2.me/submissions/dd6c1b58-a333-44a7-9a93-5060d7c61a3d

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H X : Type} [Group H] [TopologicalSpace H] [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace GlobalTheory.Orb
namespace IsGroupCoord
theorem _root_.solution {I : Type} [Fintype I] {Y : I → Type} [∀ j, NormedAddCommGroup (Y j)]
    [∀ j, NormedSpace ℝ (Y j)] {c : ∀ j, H → Y j} (h : ∀ j, IsGroupCoord (c j)) :
    IsGroupCoord fun g j => c j g := by
  choose m hm em using fun j => (h j).2.1
  choose U i hU hc hi ei using fun j => (h j).2.2
  refine ⟨continuous_pi fun j => (h j).1, ⟨fun p j => m j (p.1 j, p.2 j),
    contDiff_pi.2 fun j => (hm j).comp ((contDiff_pi.1 contDiff_fst j).prodMk (contDiff_pi.1 contDiff_snd j)),
    fun a b => funext fun j => em j a b⟩,
    univ.pi U, fun y j => i j (y j), isOpen_set_pi finite_univ fun j _ => hU j, fun g j _ => hc j g,
    contDiffOn_pi.2 fun j => (hi j).comp (contDiff_pi.1 contDiff_id j).contDiffOn fun y hy => hy j trivial,
    fun g => funext fun j => ei j g⟩
end IsGroupCoord
end GlobalTheory.Orb
