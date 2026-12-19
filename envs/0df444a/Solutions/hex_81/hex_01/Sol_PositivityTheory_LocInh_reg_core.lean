-- Prove2me | solution 1 for PositivityTheory.LocInh.reg_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:26:43.431797+00:00
-- url     : https://prove2.me/submissions/36a606c0-f4c4-4b04-8ff1-95a4ef899eac

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Theorems.hex_2b.hex_4c.Thm_PositivityTheory_LocInh_reg_isUnit
import Theorems.hex_9a.hex_aa.Thm_PositivityTheory_LocInh_reg_ne_zero
import Theorems.hex_99.hex_4f.Thm_P2M_PositivityTheory_LocInh_reg_exists__CD_280cf3ff82e4
import Theorems.hex_2d.hex_a7.Thm_PositivityTheory_LocInh_reg_galB_eigen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_a7.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_galB_eigen
import Theorems.hex_5a.hex_95.Thm_PositivityTheory_LocInh_inv_exists_iotaB
import Theorems.hex_d0.hex_7c.Thm_PositivityTheory_LocInh_inv_restrictScalars_mem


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
variable {ε : PreTilt (normInteger ℂ_[l]) l} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l).symm ε) ≠ 1)
include hζ
set_option maxHeartbeats 1600000
namespace PositivityTheory.LocInh
theorem _root_.solution (K : FinExt l) {u : Per6.Bcris l} (hu : IsUnit u)
    (eu : algebraMap (Per6.BdRp l) (Per6.BdR l) (ACris.iota ℂ_[l] l (ACris.periodT hε)) = ιCD l u)
    {b : Per6.Bcris l} (hb0 : b ≠ 0) (hb : ∀ g ∈ GK K, ∃ q : ℚ_[l], Per6.σB g b = qB l q * b)
    {n : ℕ} {y : ACris.BCrisPlus ℂ_[l] l}
    (h : invPlusD l y = cD l (ACris.periodT hε) ^ n * ιCD l b) : IsUnit b := by
  have := K.2
  obtain ⟨c, e⟩ := inv_exists_iotaB hε hζ h
  refine reg_isUnit ιCD_injective (reg_exists_ιCD hε hζ hu eu) e
    (ACris.isUnit_of_galB_eigen hε hζ (K := K.1) (reg_ne_zero ιCD_injective e hb0) fun σ => ?_)
  exact (hb _ (inv_restrictScalars_mem K σ)).imp fun _ hq => reg_galB_eigen hε hζ σ e hq
end PositivityTheory.LocInh
