-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBP.arel_vlet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:56:06.604221+00:00
-- url     : https://prove2.me/submissions/5b6259e9-5204-4d19-970d-f1d323864d4f

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
import Theorems.hex_00.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBH_arel_ins
import Theorems.hex_bf.hex_77.Thm_Formalism_FourierDecayAlt_P_PBH_brel_lift0
import Theorems.hex_f8.hex_cc.Thm_Formalism_FourierDecayAlt_P_PBH_mrel_Tm
import Theorems.hex_5d.hex_04.Thm_Formalism_FourierDecayAlt_P_PBH_rel_star
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PBP
theorem _root_.solution {σ : Wd.Site (Pr V)} {σ' : Wd.Site (Pr V')} (hp : Rel T σ.p σ'.p) (hc : Rel T σ.c σ'.c)
    (hci : Rel T σ.ci σ'.ci) (l : Wd.Letter ℂ S) : ARel T (Wd.vlet σ l) (Wd.vlet σ' l) := by
  unfold Wd.vlet Wd.Ts
  refine arel_ins _ (brel_lift0 ?_)
  split_ifs
  · exact mrel_Tm _ hp hc hci
  · intro a b
    rw [Matrix.map_apply, Matrix.map_apply]
    exact rel_star (mrel_Tm _ hp hc hci a b)
end Formalism.FourierDecayAlt.P.PBP
