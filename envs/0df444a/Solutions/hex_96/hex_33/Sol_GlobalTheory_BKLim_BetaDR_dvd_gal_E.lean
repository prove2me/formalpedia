-- Prove2me | solution 1 for GlobalTheory.BKLim.BetaDR.dvd_gal_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:48:06.231194+00:00
-- url     : https://prove2.me/submissions/f5000ccf-23cd-4482-aaa9-5251480cbacc

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiscMaps
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeFrobeniusRationalColumns
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDvdOfClosedDiscDvdEisensteinPow
import Definitions.hex_52.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCongrPowE
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfPropertiesStatement
import Definitions.hex_1f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvLiftStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_36.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBetaOfDiscCocycle
import Theorems.hex_60.hex_1b.Thm_P2M_GlobalTheory_RingBasics____A_824f057020de
import Theorems.hex_68.hex_1d.Thm_P2M_ThetaFrobeniusA_Bridge_RingBasics____A_de3a67032ae3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.BetaDR
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BKLim.BetaDR
theorem _root_.solution (bk : BK K) (g : GQ l) : bk.ev bk.E ∣ Per.σA g (bk.ev bk.E) := by
  rw [← Ideal.mem_span_singleton, bk.span_ev, RingHom.mem_ker, GlobalTheory.RingBasics.θ_σA]
  have h : Per.θ l (bk.ev bk.E) = 0 := by
    rw [← RingHom.mem_ker, ← bk.span_ev]; exact Ideal.mem_span_singleton_self _
  rw [h, map_zero]
end GlobalTheory.BKLim.BetaDR
