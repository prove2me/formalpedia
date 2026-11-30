-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.memCritL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:29:42.284244+00:00
-- url     : https://prove2.me/submissions/5d7431f2-0ad8-4a1d-88aa-4361ae2950a2

import Definitions.hex_95.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrobeniusLevels
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_3c.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsFracOL
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_6c.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesFinal
import Theorems.hex_10.hex_88.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_memCrit_of_free
import Theorems.hex_4b.hex_d4.Thm_Formalism_MainNotions_UnusedSlot80_BCF_isFrac_OL
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_c7.hex_ee.Thm_Formalism_MainNotions_UnusedSlot80_levCoeff_of_pt
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified
import Theorems.hex_47.hex_36.Thm_Formalism_MainNotions_UnusedSlot80_points_exist_of_ring_condition
import Theorems.hex_8a.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_caseA_of_unram__92712bd70041


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser Formalism.MainNotions.N.Pv.LocalLengthBound.MC
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (h1f : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeFreeGlobal D HW F) (h3 : Formalism.MainNotions.DeltaInvariantLattices.P3 D HW F Cm) (h4 : Formalism.MainNotions.DeltaInvariantLattices.P4 D HW F Cm)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5 D HW F) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) (h11 : Formalism.MainNotions.RamifiedCoefficientChains.adm11 D) :
    ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL), CaseA K LL → 5 ≤ l →
      haveI := Formalism.MainNotions.UnusedSlot80.neZero_finrank_max_unramified K
      MemCrit ((HW l).W K 1 LL hG) := by
  intro l _ K LL hG hCA h5l
  haveI := Formalism.MainNotions.UnusedSlot80.neZero_finrank_max_unramified K
  have hCW : Formalism.MainNotions.LiftingTheory.CaseA ((HW l).W K 1 LL hG) :=
    Formalism.MainNotions.UnusedSlot80.caseA_of_unram' (D.loc l) (HW l) hG hCA.1 hCA.2.1
  have hLev := Formalism.MainNotions.UnusedSlot80.levCoeff_of_pt D HW F Cm h4 (Formalism.MainNotions.UnusedSlot80.points_exist_of_ring_condition D HW F h9) l K LL hCA h5l
  exact memCrit_of_free _ hCW (Formalism.MainNotions.UnusedSlot80.BCF.isFrac_OL LL) (h1f l K 1 LL hG) (h3 l K 1 LL hG) hLev
    (h5 l K 1 LL hG) (h11 l K LL).2.2
end Formalism.MainNotions.N.Pv.LocalLengthBound
