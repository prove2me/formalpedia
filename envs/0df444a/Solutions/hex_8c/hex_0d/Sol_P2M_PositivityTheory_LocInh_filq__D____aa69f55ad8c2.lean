-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh_filq__D____aa69f55ad8c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:21:26.322882+00:00
-- url     : https://prove2.me/submissions/67922c26-53ff-46a2-9fea-adc36dde3ee1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Theorems.hex_02.hex_d3.Thm_P2M_PositivityTheory_LocInh_filq_tiltMap__1_996341a543f8
import Theorems.hex_b1.hex_98.Thm_P2M_PositivityTheory_LocInh__D_aD_c0e04afa3cc2
import Theorems.hex_83.hex_ed.Thm_P2M_PositivityTheory_LocInh_untilt___root_3b56e084dc36
import Theorems.hex_56.hex_64.Thm_PositivityTheory_LocInh_frob_ainfMap_teich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace PositivityTheory.LocInh
theorem _root_.solution (AI : LocAinf l P) :
    Per6.θD l (Per6.aD l AI.π₁) = ((AI.ζ 1 : OC l) : ℂ_[l]) - 1 := by
  rw [LocAinf.π₁, map_sub, map_sub, map_one, map_one, θD_aD, frob_ainfMap_teich,
    WittVector.fontaineTheta_teichmuller, filq_tiltMap_ε1, untilt_ε_root]
  rfl
end PositivityTheory.LocInh
