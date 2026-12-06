-- Prove2me | solution 1 for GlobalTheory.LocNoDef.noDefect
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:35:14.464008+00:00
-- url     : https://prove2.me/submissions/4c8c5e95-7080-477c-a260-09afcda01477

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameStandardLatticeHermitianIntegralStatement
import Definitions.hex_0a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFamilyUnitriangularChangeOfMemFrameUnipotentStatement
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairingLeadingMinorEqOfUnitriangularChangesStatement
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramDetJoinedFamilyEqPmNormDifferenceStatement
import Definitions.hex_44.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SaturatedSpanOfGramDetIsUnitIntegralLatticeStatement
import Definitions.hex_e8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermNoDefectPrimeToInvariants
import Theorems.hex_af.hex_61.Thm_GlobalTheory_LocNoDef_noDefect_gen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocNoDef
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
theorem solution : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (p : PlF D), (FP p).RelG (LocNG.theta (Z.M p)) → (FP p).PrimeTo → ∀ (d : LocNG.Datum (FP p)) (t : Loc.Term (Vp D p) (Z.M p) D.R.rS), LocNG.IsTermOver (FP p) d t → ¬ LocNG.BBne (H := locH Z p) t := by
  exact fun _ _ FP p hR hP d t ht => noDefect_gen _ (FP p) hR hP d t ht
