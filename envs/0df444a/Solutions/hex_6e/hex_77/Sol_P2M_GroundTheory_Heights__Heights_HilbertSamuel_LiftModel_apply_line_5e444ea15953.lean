-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_apply_line_5e444ea15953
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:42:40.261677+00:00
-- url     : https://prove2.me/submissions/9f3b1385-8b35-4ac1-a10b-e918e4a0eef4

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_ba.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_hyps_inhabited_line_2d42bf262701

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LiftModel
theorem _root_.solution (h : LiftModel.Statement) :
    ∃ (a : ℕ) (ι' : Type) (_ : Fintype ι') (x' : ι' → ProjLine.FnField),
      1 ≤ a ∧ (∀ j, x' j ∈ chartLat ProjLine.y (a • fun _ : Unit => (1 : ℤ)) 1) ∧
        KH.GeneratesOn ProjLine.y (a • fun _ : Unit => (1 : ℤ)) x' ∧
        Birational (fun p : Σ _ : Unit, ι' => x' p.2) :=
  h Unit (GlobalTheory (Fin 2)) ProjLine.FnField ProjLine.y 1 (fun _ => 1) LiftModel.hyps_inhabited_line.1
    LiftModel.hyps_inhabited_line.2.1 LiftModel.hyps_inhabited_line.2.2.1 LiftModel.hyps_inhabited_line.2.2.2.1
    LiftModel.hyps_inhabited_line.2.2.2.2
end LiftModel
end GroundTheory.Heights₂.Heights.HilbertSamuel
