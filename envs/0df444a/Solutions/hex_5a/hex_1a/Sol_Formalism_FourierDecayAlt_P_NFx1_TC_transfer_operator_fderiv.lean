-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx1.TC.transfer_operator_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:42:01.039811+00:00
-- url     : https://prove2.me/submissions/145bf1c4-1730-4a7f-9460-ce286e28fb65

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_63.hex_24.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_cw_tL
import Theorems.hex_70.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_radSp_fam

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
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.NFx1.TC
theorem _root_.solution {Φ : Fn k r (Wq →L[ℂ] Wp)} (hΦ : Φ ∈ RadSp k r z z' π π') {c : Fin r → ℂ} {g : Mx k r}
    (hx : (c, g) ∈ DomR k r z z') (Y : ℂ) (a b : Fin 2) (v : Fin r → ℂ) :
    fderiv ℝ (fun c' => tL k r z z' (Fin.last r) Y a b (Φ c') g) c v =
      tL k r z z' (Fin.last r) Y a b (fun g' => fderiv ℝ (fun c' => Φ c' g') c v) g :=
  (cw_tL (E := Wq →L[ℂ] Wp) z z' Y a b).comm _ (Qx5.isOpen_OpR k r z z') Φ (radSp_fam hΦ) (c, g)
    (Qx5.DomR_sub_OpR hx) hx.2.1 v
end Formalism.FourierDecayAlt.P.NFx1.TC
