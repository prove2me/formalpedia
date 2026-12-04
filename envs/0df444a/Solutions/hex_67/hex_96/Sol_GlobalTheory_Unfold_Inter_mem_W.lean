-- Prove2me | solution 1 for GlobalTheory.Unfold.Inter.mem_W
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:50.298329+00:00
-- url     : https://prove2.me/submissions/611212d8-faf7-4647-8d7d-db72d1dfaed4

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
import Theorems.hex_6a.hex_fd.Thm_GlobalTheory_Unfold_Inter_fvec_mem
import Theorems.hex_18.hex_e3.Thm_GlobalTheory_Unfold_Inter_range_le_M
import Theorems.hex_48.hex_1e.Thm_P2M_GlobalTheory_Unfold_Inter_range_le_M__78b95d25fa7e
import Theorems.hex_c2.hex_09.Thm_GlobalTheory_Unfold_Inter_orth_comb
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Inter
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace GlobalTheory.Unfold.Inter
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (w : S.V) :
    w ∈ Wsp F F' ↔ ∀ m ∈ Msp F F', S.hT m w = 0 := by
  constructor
  · rintro hw _ ⟨⟨c, c'⟩, rfl⟩
    have h1 : pair F w = 0 := congrArg Prod.fst hw
    have h2 : pair F' w = 0 := congrArg Prod.snd hw
    rw [LinearMap.coprod_apply, map_add, LinearMap.add_apply, orth_comb F w h1, orth_comb F' w h2, add_zero]
  · intro h
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · exact h _ (range_le_M F F' (fvec_mem F a))
    · exact h _ (range_le_M' F F' (fvec_mem F' a))
end GlobalTheory.Unfold.Inter
