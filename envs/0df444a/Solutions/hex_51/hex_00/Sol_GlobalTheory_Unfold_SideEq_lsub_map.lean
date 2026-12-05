-- Prove2me | solution 1 for GlobalTheory.Unfold.SideEq.lsub_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:41:42.833385+00:00
-- url     : https://prove2.me/submissions/2619a446-7b38-45d1-aff5-227331820aae

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_95.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowRepresentativesUpToFrameAdaptedIsometryStatement
import Definitions.hex_c8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotentStatement
import Definitions.hex_88.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesEqOfAdaptedIsometryInnerLatticesEq
import Theorems.hex_51.hex_2a.Thm_GlobalTheory_Unfold_SideEq_map_orth
import Theorems.hex_0b.hex_6b.Thm_GlobalTheory_Unfold_SideEq_map_toO
import Theorems.hex_5a.hex_5d.Thm_GlobalTheory_Unfold_SideEq_map_xsp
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
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.SideEq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {T : D.host.E} {F G : LFlag (VS D) D.R.rS T} {g : GV D} (hg : Adapt g F G) (Λ : LV D) :
    Lsub (Formalism.HermitianLatticesTheory.gmap g Λ) G = Formalism.HermitianLatticesTheory.gmap g (Lsub Λ F) := by
  have hinj : Function.Injective ((g : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) :=
    g.injective
  simp only [Lsub, Lrep, Formalism.HermitianLatticesTheory.gmap]
  rw [Submodule.map_inf _ hinj, Submodule.map_sup, Submodule.map_inf _ hinj, map_toO, map_toO, map_orth hg.1,
    map_xsp hg]
