-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx1.TC.cw_chat2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:31.578145+00:00
-- url     : https://prove2.me/submissions/2ac2da0a-7a46-427d-8201-8cb051498ace

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_e9.hex_b5.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cd_qminor
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_3e.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_ite
import Theorems.hex_1a.hex_98.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cw_sum
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_70.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_ite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx1 Formalism.FourierDecayAlt.P.NFx1.TC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)}
namespace Formalism.FourierDecayAlt.P.NFx1.TC
theorem _root_.solution (u : ℂ) (a a' β β' : Mx k r → Fin (mdim k r i) → ℂ) :
    CW k r i (fun f : Mx k r → E => chat2L (EH k r) (posL k r i) u a a' β β' f) :=
  cw_sum _ _ fun i₁ _ => cw_sum _ _ fun i₂ _ => cw_sum _ _ fun j₁ _ => cw_sum _ _ fun j₂ _ =>
    ((cd_qminor (skip2 i₁ i₂) (skip2 j₁ j₂) u).cw.coef _).ite _
end Formalism.FourierDecayAlt.P.NFx1.TC
