-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx1.TC.CW.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:28:47.517113+00:00
-- url     : https://prove2.me/submissions/e1fa5801-a080-4395-9134-0375e6ed99db

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add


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
namespace CW
theorem _root_.solution {T S : (Mx k r → E) → Mx k r → E} (hT : CW k r i T) (hS : CW k r i S) :
    CW k r i (fun f x => T f x + S f x) := by
  refine ⟨fun U₀ hU₀ Φ hΦ x hx hg => (hT.diff U₀ hU₀ Φ hΦ x hx hg).add (hS.diff U₀ hU₀ Φ hΦ x hx hg), ?_⟩
  intro U₀ hU₀ Φ hΦ x hx hg v
  have h1 := hT.diff U₀ hU₀ Φ hΦ x hx hg
  have h2 := hS.diff U₀ hU₀ Φ hΦ x hx hg
  show fderiv ℝ (fun c' => T (Φ c') x.2 + S (Φ c') x.2) x.1 v = _
  rw [show (fun c' => T (Φ c') x.2 + S (Φ c') x.2) = (fun c' => T (Φ c') x.2) + (fun c' => S (Φ c') x.2) from rfl,
    fderiv_add h1 h2, _root_.add_apply, hT.comm U₀ hU₀ Φ hΦ x hx hg v,
    hS.comm U₀ hU₀ Φ hΦ x hx hg v]
end CW
end Formalism.FourierDecayAlt.P.NFx1.TC
