-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeIntegralPts_proof_2ad87a6c4be5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:56:05.899818+00:00
-- url     : https://prove2.me/submissions/08729e2b-dddf-42e3-a841-3c11f37b39ff

import Mathlib
import Definitions.hex_9c.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeComponents
import Definitions.hex_75.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChart
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_a9.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRadicalBaseChange
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_38.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConePtsIntegral
import Theorems.hex_c5.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_complexFibreIdeal_isRadical_04baf0d38c1f
import Theorems.hex_11.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_fundCycle_apply_of_isRadical_cfa81f886234
import Theorems.hex_8f.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_goodProjExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar ptsIntegral ptsIntegralAt pot)
namespace GroundTheory.Heights₂.Heights
namespace ConeIntegralPts
theorem _root_.solution (hC : ConeIntegralComponents.Statement)
    (hW : ConeIntegralChart.Statement) : ConeIntegralPts.Statement := by
  intro n e S hS P u hP hu
  have hrad := complexFibreIdeal_isRadical hP
  have hΨ := ReciprocityTheory.ChartRestriction.G.Geo.goodProjExists Unit (PBlk n) P e hP
  have hpts : ptsIntegral P (pot fun _ : Fin e => IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS)
      (IndefiniteRowSideFullHecke.ArithBezout.logFormNorm S hS u) =
      ptsIntegralAt P hΨ.choose (pot fun _ : Fin e => IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS)
        (IndefiniteRowSideFullHecke.ArithBezout.logFormNorm S hS u) := by
    unfold ptsIntegral
    rw [dif_pos hΨ]
  rw [hpts, ← hW n e S hS P u hΨ.choose hP hu hΨ.choose_spec, ← hC n e _ P u hP hu, cycleIntegral]
  refine Finset.sum_congr rfl fun W hWm => ?_
  rw [fundCycle_apply_of_isRadical hrad hWm, Nat.cast_one, one_mul]
end ConeIntegralPts
end GroundTheory.Heights₂.Heights
