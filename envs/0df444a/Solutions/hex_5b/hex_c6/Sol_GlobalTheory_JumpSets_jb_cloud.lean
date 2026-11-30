-- Prove2me | solution 1 for GlobalTheory.JumpSets.jb_cloud
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:56:18.724055+00:00
-- url     : https://prove2.me/submissions/ab3d7dea-641b-4366-a51a-a9189bb4aa4d

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}
namespace GlobalTheory.JumpSets
theorem _root_.solution (F : JFacts L j ρ) {q : ℚ} (hq : q ∈ cloudJ D j ρ) :
    sz D j ρ ≤ q - c0 D ∧ ((q - c0 D : ℚ) : ℝ) ≤ ((sz D j ρ : ℚ) : ℝ) + L.Sc := by
  obtain ⟨a, rfl⟩ := hq
  have h1 := F.v_nonneg a
  have h2 := F.v_le a
  refine ⟨by linarith, ?_⟩
  have e : ((sz D j ρ + (D.hc ρ).v a + c0 D - c0 D : ℚ) : ℝ) =
      ((sz D j ρ : ℚ) : ℝ) + (((D.hc ρ).v a : ℚ) : ℝ) := by push_cast; ring
  rw [e]; linarith
end GlobalTheory.JumpSets
