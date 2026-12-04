-- Prove2me | solution 1 for GlobalTheory.WachQN.saturated_caseA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:26:59.010888+00:00
-- url     : https://prove2.me/submissions/0277aeae-6999-4c6e-82b5-c4aca9fe1088

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_5a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdditiveOfSumFor
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
import Definitions.hex_13.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinesAtOfLatticeAtLevels
import Definitions.hex_fc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsOverLettersOfCrysWith
import Definitions.hex_90.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulIntegralBis
import Definitions.hex_6e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsCrystallineJumpsOfIsIsoMatrixGaloisRepresentat
import Definitions.hex_49.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeUsedPropertiesOfAdmitted
import Theorems.hex_37.hex_30.Thm_GlobalTheory_Cmp_WachMonoidal_isCrys_of_equiv
import Theorems.hex_1b.hex_c9.Thm_GlobalTheory_HTW_Rec_isCrys_of_equiv
import Theorems.hex_c2.hex_fd.Thm_GlobalTheory_NL_Isog_isog_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.WachQN
namespace GlobalTheory.WachQN
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL) :
    GlobalTheory.WachUse.Saturated ((HW l).W K 1 LL hA.2.2) := by
  intro T' T f hT hb x hx
  have hT' : IsCrys ((D.loc l).PD K) T'.ρ :=
    GlobalTheory.HTW.Rec.isCrys_of_equiv ((D.loc l).PD K) (LinearEquiv.ofBijective f.f hb) f.equiv hT
  exact ((GlobalTheory.NL.Isog.isog_loc (HW l) K 1 LL hA.2.2 T' T f hT' hT hb).2.2 x).1 hx
end GlobalTheory.WachQN
