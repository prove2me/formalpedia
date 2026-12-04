-- Prove2me | solution 1 for GlobalTheory.KeyRel.tri_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:27:08.486635+00:00
-- url     : https://prove2.me/submissions/b136a5b0-6ef4-424e-8673-3dde6752e50f

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermRowDoubleCosetEqIffIsometriesStatement
import Definitions.hex_5d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowDoubleCosetInnerDataOneRationalClass
import Theorems.hex_19.hex_55.Thm_GlobalTheory_KeyRel_xsp_map_of_tri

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
open GlobalTheory GlobalTheory.KeyRel
variable {D : D7}
namespace GlobalTheory.KeyRel
theorem _root_.solution {T T' T'' : D.host.E} {P : LFlag (VS D) D.R.rS T} {Q : LFlag (VS D) D.R.rS T'}
    {R : LFlag (VS D) D.R.rS T''} {φ ψ : GV D}
    (hφ : ∀ a : Fin (D.R.rS + 1), φ (frame P a) - frame Q a ∈ Xflag Q a.val)
    (hψ : ∀ a : Fin (D.R.rS + 1), ψ (frame Q a) - frame R a ∈ Xflag R a.val) :
    ∀ a : Fin (D.R.rS + 1), (ψ * φ) (frame P a) - frame R a ∈ Xflag R a.val := by
  intro a
  have e : (ψ * φ) (frame P a) - frame R a = ψ (φ (frame P a) - frame Q a) + (ψ (frame Q a) - frame R a) := by
    show ψ (φ (frame P a)) - frame R a = _
    rw [map_sub]; abel
  rw [e]
  exact add_mem ((xsp_map_of_tri Q R ψ hψ).2 a.val (Submodule.mem_map_of_mem (hφ a))) (hψ a)
end GlobalTheory.KeyRel
