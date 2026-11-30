-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx1.TC.diff_of_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T04:51:14.488872+00:00
-- url     : https://prove2.me/submissions/6646d414-7d1c-4f64-8b4a-28a06496a6ee

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Theorems.hex_13.hex_28.Thm_Formalism_FourierDecayAlt_P_Qx3_fam_differentiableAt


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
theorem _root_.solution {T : (Mx k r → E) → Mx k r → E}
    (hp : ∀ (U₀ : Set ((Fin r → ℂ) × Mx k r)) (Φ : Fn k r E), SmoothFam k r i U₀ Φ →
      SmoothFam k r i U₀ (fun c => T (Φ c)))
    {U₀ : Set ((Fin r → ℂ) × Mx k r)} {Φ : Fn k r E} (h : SmoothFam k r i U₀ Φ) {x : (Fin r → ℂ) × Mx k r}
    (hx : x ∈ U₀) (hg : x.2 ∈ Glev k r i) : DifferentiableAt ℝ (fun c' => T (Φ c') x.2) x.1 :=
  Qx3.fam_differentiableAt (hp U₀ Φ h) hx hg
end Formalism.FourierDecayAlt.P.NFx1.TC
