-- Prove2me | solution 1 for GlobalTheory.Unfold.InnerLoc.mem_localLattice_lrep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:13.951665+00:00
-- url     : https://prove2.me/submissions/7b370603-b61f-4c74-898e-3b059742a353

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLattices
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
import Theorems.hex_d5.hex_a0.Thm_GlobalTheory_Unfold_InnerLoc_exists_split
import Theorems.hex_c7.hex_c9.Thm_GlobalTheory_Unfold_InnerLoc_sigP_perp
import Theorems.hex_f1.hex_41.Thm_GlobalTheory_Unfold_InnerLoc_sub_sigP_mem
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
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.InnerLoc
variable {D : D7}
variable (Z : LocDat D) (p : PlF D)
theorem solution {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Λ : LV D)
    (hΛ : Submodule.IsLattice D.host.E Λ) (Fr : LocNG.FrameD (locH Z p) D.R.rS)
    (hf : Fr.f = fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) (z : Vp D p) (hzΛ : z ∈ lattice₂ D Z.M p Λ)
    (hz : z ∈ (locH Z p).perp ((locH Z p).X Fr.f)) : z ∈ lattice₂ D Z.M p (Lrep Λ G) := by
  obtain ⟨m, l, c, hl, hint, hphi⟩ := exists_split G Λ hΛ
  have h := sub_sigP_mem Z p G Λ l c hl hint hphi z hzΛ
  rwa [sigP_perp Z p G l c Fr hf z hz, sub_zero] at h
