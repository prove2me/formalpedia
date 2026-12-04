-- Prove2me | solution 1 for GlobalTheory.Unfold.Model.lrel_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:19:39.048654+00:00
-- url     : https://prove2.me/submissions/6f78cd0f-bbf4-4897-9121-61b7b042701b

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Theorems.hex_d4.hex_fb.Thm_GlobalTheory_Unfold_Model_gmap_one
import Theorems.hex_d5.hex_ed.Thm_GlobalTheory_Unfold_Model_gmap_mul
import Theorems.hex_f9.hex_2c.Thm_GlobalTheory_Unfold_Model_one_mem_stabL
import Theorems.hex_5b.hex_66.Thm_GlobalTheory_Unfold_Model_gdat_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
namespace GlobalTheory.Unfold.Model
theorem _root_.solution : Equivalence (LRel F F') := by
  refine ⟨fun Λ => ⟨1, one_mem_stabL F F' Λ⟩, ?_, ?_⟩
  · rintro a b ⟨h, hh, e⟩
    have hi : h⁻¹ ∈ H0 F F' := (StabilizingSubgroup F F').inv_mem hh
    refine ⟨h⁻¹, hi, ?_⟩
    rw [← gdat_congr F F' hi e, ← gmap_mul, inv_mul_cancel, gmap_one]
  · rintro a b c ⟨h, hh, e⟩ ⟨k, hk, e'⟩
    refine ⟨k * h, (StabilizingSubgroup F F').mul_mem hk hh, ?_⟩
    rw [gmap_mul, gdat_congr F F' hk e, e']
end GlobalTheory.Unfold.Model
