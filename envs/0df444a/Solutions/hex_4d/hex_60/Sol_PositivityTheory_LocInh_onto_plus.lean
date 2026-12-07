-- Prove2me | solution 1 for PositivityTheory.LocInh.onto_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:11:34.989694+00:00
-- url     : https://prove2.me/submissions/ec11ffbb-4b81-44f3-a454-68a9531f079f

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Theorems.hex_33.hex_d6.Thm_PositivityTheory_LocInh_onto_eigen
import Theorems.hex_15.hex_1f.Thm_PositivityTheory_LocInh_onto_fixed
import Theorems.hex_2e.hex_35.Thm_PositivityTheory_LocInh_onto_cancel
import Theorems.hex_20.hex_3b.Thm_PositivityTheory_LocInh_onto_injective
import Theorems.hex_a8.hex_bb.Thm_PositivityTheory_LocInh_away_exists_self
import Theorems.hex_69.hex_57.Thm_P2M_PositivityTheory_LocInh__B_cB_f1900dbe845a
import Theorems.hex_df.hex_d8.Thm_PositivityTheory_LocInh_frob_phi_tA
import Theorems.hex_44.hex_a2.Thm_PositivityTheory_LocInh_invPlusD_algebraMap
import Theorems.hex_3f.hex_b2.Thm_PositivityTheory_LocInh_inv_map_frac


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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution {y : ACris.BCrisPlus ℂ_[l] l} {n : ℕ}
    (hy : ACris.phiPlus ℂ_[l] l y = (l : ACris.BCrisPlus ℂ_[l] l) ^ n * y) :
    ∃ x : Per6.Bcris l, Per6.φB l x = x ∧ cD l (Per6.tA l) ^ n * ιCD l x = invPlusD l y := by
  obtain ⟨m, a, ha⟩ := away_exists_self y
  have h1 := onto_eigen (onto_injective invPlusD_algebraMap (cD_injective l))
    ACris.phiPlus_algebraMap ha hy
  obtain ⟨x, hx, e⟩ := onto_fixed φB_cB (cB_isFrac l) (map_natCast _ l) frob_phi_tA m h1
  exact ⟨x, hx, onto_cancel invPlusD_algebraMap (cD_l_ne_zero l) ha (inv_map_frac (ιCD_fac l) e)⟩
end PositivityTheory.LocInh
