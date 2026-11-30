-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LogDetDerivative_equiv_7621680c24fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:10:39.945286+00:00
-- url     : https://prove2.me/submissions/83c6eb1e-6077-4959-9d82-b24ac77671fd

import Mathlib
import Definitions.hex_fe.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLattice
import Definitions.hex_6b.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StandardLatticeVecIndep
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
import Theorems.hex_81.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LogDetDerivative_intersectionNumber_baseChange_380f38d27535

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
open Matrix Equiv
open scoped ComplexOrder
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LogDetDerivative
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.HilbertSamuel.LogDetDerivative.Statement ↔
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.LogDetDerivative.Statement := by
  constructor
  · intro h m F t
    refine h m F.G (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.entryDeriv F.G) F.posDef
      (fun s i j ↦ ?_) t
    have hd := ((F.smooth i j).differentiable (by norm_num) s).hasDerivAt
    simpa [GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.entryDeriv] using hd
  · intro _
    exact LogDetDerivative.intersectionNumber_baseChange
end LogDetDerivative
end GroundTheory.Heights₂.Heights.HilbertSamuel
