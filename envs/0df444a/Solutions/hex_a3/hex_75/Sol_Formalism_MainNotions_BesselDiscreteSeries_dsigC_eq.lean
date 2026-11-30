-- Prove2me | solution 1 for Formalism.MainNotions.BesselDiscreteSeries.dsigC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:31:00.511091+00:00
-- url     : https://prove2.me/submissions/bb511691-9dca-4de2-a74d-8f44d049b325

import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
import Definitions.hex_92.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_InfCharAct
import Theorems.hex_90.hex_b0.Thm_Formalism_MainNotions_BesselDiscreteSeries_thetaJ_cpart1
import Theorems.hex_ab.hex_0c.Thm_Formalism_MainNotions_BesselDiscreteSeries_thetaJ_cpart2
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselDiscreteSeries
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BesselDiscreteSeries
theorem _root_.solution (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (Y : Matrix (Fin n) (Fin n) ℂ) (v : H) :
    Formalism.L2.SG.LitS.dsigC ε σ Y v = dS σ (S7.cpart1 ε Y) v + Complex.I • dS σ (S7.cpart2 ε Y) v := by
  unfold Formalism.L2.SG.LitS.dsigC
  rw [thetaJ_cpart1, thetaJ_cpart2]
  rfl
end Formalism.MainNotions.BesselDiscreteSeries
