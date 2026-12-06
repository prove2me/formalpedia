-- Prove2me | solution 2 for PositivityTheory.ThKF.PC.polCount_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:29:55.851191+00:00
-- url     : https://prove2.me/submissions/9ce24d43-11ae-4388-9b2f-8c76e5bc9c86

import Definitions.hex_f2.hex_7d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCountDef
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Theorems.hex_8d.hex_74.Thm_PositivityTheory_ThKF_PC_pol_le
import Theorems.hex_43.hex_08.Thm_PositivityTheory_ThKF_PC_exists_fock
import Theorems.hex_5f.hex_2f.Thm_PositivityTheory_ThKF_PC_rank_tens
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.PC
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKF.PC
theorem _root_.solution (hF : FockEx) (hV : VacLine) : PolCount := by
  intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hp
  obtain ⟨A, C, Φ, h1, h2, h3, h4⟩ := exists_fock hF hp
  exact (Submodule.rank_mono (pol_le hV M hp.base.cm hp.base.std h1 h2 h3 h4)).trans
    ((rank_range_le Φ).trans rank_tens)
end PositivityTheory.ThKF.PC
