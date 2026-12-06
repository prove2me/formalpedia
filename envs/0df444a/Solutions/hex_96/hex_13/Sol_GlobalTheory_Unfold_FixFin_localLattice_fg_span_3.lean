-- Prove2me | solution 3 for GlobalTheory.Unfold.FixFin.localLattice_fg_span
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:30:07.142337+00:00
-- url     : https://prove2.me/submissions/eb3f28f0-bfe2-4e44-ae1c-91349d7db7db

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemH0sub
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalAutomorphismLocalExtensionMovesLatticesStatement
import Definitions.hex_23.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalLatticeClassesFiniteLocalOrbitsStatement
import Definitions.hex_1a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NumberFieldLatticeDeterminedByLocalLatticesStatement
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteRationalIsometriesFixingFramesConjStabiliz
import Theorems.hex_5f.hex_dc.Thm_GlobalTheory_Unfold_GlueOrbit_localLattice_fg_and_span_eq_top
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
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.FixFin
variable {D : D7}
theorem _root_.solution (Z : LocDat D) (Λ : LV D) (h : Submodule.IsLattice D.host.E Λ) (p : PlF D) :
    (lattice₂ D Z.M p Λ).FG ∧ Submodule.span (D.s.atP p).Ep (lattice₂ D Z.M p Λ : Set (Vp D p)) = ⊤ := by
  first
  | exact ⟨((GlobalTheory.Unfold.GlueOrbit.localLattice_fg_and_span_eq_top Z Λ h p)).1, ((GlobalTheory.Unfold.GlueOrbit.localLattice_fg_and_span_eq_top Z Λ h p)).2⟩
  | (intros; exact ⟨((GlobalTheory.Unfold.GlueOrbit.localLattice_fg_and_span_eq_top Z Λ h p)).1, ((GlobalTheory.Unfold.GlueOrbit.localLattice_fg_and_span_eq_top Z Λ h p)).2⟩)
  | (apply GlobalTheory.Unfold.GlueOrbit.localLattice_fg_and_span_eq_top <;> first | assumption | infer_instance)
