-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.universal_general_of_window
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:35:10.26584+00:00
-- url     : https://prove2.me/submissions/79e7e90b-4fc3-4fef-be1a-369b0712d9fd

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_37.hex_23.Thm_Formalism_MainNotions_UnusedSlot80_universal_general_of_sections
import Theorems.hex_b5.hex_19.Thm_Formalism_MainNotions_UnusedSlot80_univSecL_of
import Theorems.hex_42.hex_07.Thm_Formalism_MainNotions_UnusedSlot80_secRestL_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Submodule
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.UnivC
theorem solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hAdm : AdmUnivA D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (hDR : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm15 D) (hKW : KillWinL D HW)
    (hGen : UnivGenL D HW) : UniversalComponentCaseA D HW F Cm := by
  exact Formalism.MainNotions.UnusedSlot80.universal_general_of_sections (D) (HW) (F) (Cm) (hAdm) (h9) (hH) (hDR) (Formalism.MainNotions.UnusedSlot80.univSecL_of (D) (HW) (F) (Cm) (hAdm) (h9) (hH) (Formalism.MainNotions.UnusedSlot80.secRestL_of (D) (HW) (F) (Cm) (hAdm) (h9) (hH) (hKW))) (hGen)
