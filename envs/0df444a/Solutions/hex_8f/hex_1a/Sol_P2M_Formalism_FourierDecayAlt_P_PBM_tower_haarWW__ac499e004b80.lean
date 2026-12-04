-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_PBM_tower_haarWW__ac499e004b80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:07:13.487357+00:00
-- url     : https://prove2.me/submissions/a8fb813d-864a-4214-8e9d-676a35755108

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_95.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBM_levMt_cont
import Theorems.hex_ce.hex_a8.Thm_Formalism_FourierDecayAlt_P_PBM_tower_haarW
import Theorems.hex_23.hex_5e.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_tower_haarW__0abe28bc7793
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (T : D.LevTower k r Wp Wq) (hT : D.TowerNormalised T) (i : ℕ) (hi : i ≤ r)
    (h : i + (r - i) = r) :
    T.base.μW.prod T.base.μW' =
      ((T.bs i).μW.prod (T.bs i).μW').map (Prod.map (levMt i (r - i) h) (levMt i (r - i) h)) := by
  have : IsFiniteMeasure (T.bs i).μW := ⟨by rw [(hT i hi).1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (T.bs i).μW' := ⟨by rw [(hT i hi).2.1]; exact ENNReal.one_lt_top⟩
  have hm : Measurable (levMt (k := k) i (r - i) h) := (levMt_cont i (r - i) h).measurable
  rw [tower_haarW T hT i hi h, tower_haarW' T hT i hi h, Measure.map_prod_map _ _ hm hm]
end Formalism.FourierDecayAlt.P.PBM
