-- Prove2me | solution 1 for GlobalTheory.Unfold.FixFin.mem_Aut
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:30:50.423495+00:00
-- url     : https://prove2.me/submissions/2ae55181-5074-4e06-aac0-b6ebe3d95e33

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
import Theorems.hex_02.hex_1e.Thm_GlobalTheory_Unfold_FixFin_img_inv
import Theorems.hex_25.hex_9a.Thm_GlobalTheory_Unfold_FixFin_img_mul
import Theorems.hex_2b.hex_98.Thm_GlobalTheory_Unfold_FixFin_img_one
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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Formalism.MainNotions.S.Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
theorem solution {g : V ≃ₗ[E] V} {Λ : Submodule M.L.O V} : g ∈ LocNG.Aut Λ ↔ LocNG.img g Λ = Λ := by
  constructor
  · intro hg
    unfold LocNG.Aut at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => exact img_one Λ
    | mul x y _ _ hx hy => rw [img_mul, hy, hx]
    | inv x _ hx => exact img_inv hx
  · intro h; exact Subgroup.subset_closure h
