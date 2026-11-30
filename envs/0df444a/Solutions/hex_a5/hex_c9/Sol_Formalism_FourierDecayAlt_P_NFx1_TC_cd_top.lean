-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx1.TC.cd_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:02:32.450003+00:00
-- url     : https://prove2.me/submissions/e50820df-058c-40ba-81a9-91e162c08c80

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_f0.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cd_id
import Theorems.hex_91.hex_7b.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cd_zero
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_3a.hex_bd.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cd_eh
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul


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
theorem _root_.solution (u : ℂ) (a b : Fin (mdim k r i)) :
    CD (E := E) k r i (fun f => QuantumDeterminants.Top (EH k r) u (posL k r i a) (posL k r i b) f) := by
  by_cases h : posL k r i a = posL k r i b
  · have := ((cd_id (E := E) (k := k) (r := r) (i := i)).smul u).add (cd_eh a b)
    have e : (fun f : Mx k r → E => QuantumDeterminants.Top (EH k r) u (posL k r i a) (posL k r i b) f) =
        fun f x => u • f x + EH k r (posL k r i a) (posL k r i b) f x := by
      funext f x
      simp only [QuantumDeterminants.Top, if_pos h]
    rw [e]
    exact this
  · have := (cd_zero (E := E) (k := k) (r := r) (i := i)).add (cd_eh a b)
    have e : (fun f : Mx k r → E => QuantumDeterminants.Top (EH k r) u (posL k r i a) (posL k r i b) f) =
        fun f x => 0 + EH k r (posL k r i a) (posL k r i b) f x := by
      funext f x
      simp only [QuantumDeterminants.Top, if_neg h]
    rw [e]
    exact this
end Formalism.FourierDecayAlt.P.NFx1.TC
