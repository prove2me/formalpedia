-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEX.ms_mMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:36:01.720951+00:00
-- url     : https://prove2.me/submissions/ec327382-e3c0-4a68-b930-6a72e4ca8fc2

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_7e.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperDomP
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
import Definitions.hex_69.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXPbSmooth
import Theorems.hex_54.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_conjT
import Theorems.hex_93.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_const
import Theorems.hex_09.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_inv
import Theorems.hex_f2.hex_29.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_mul
import Theorems.hex_f5.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_measurable_block_three
import Theorems.hex_a4.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBI_ms_ofC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX
open Formalism.FourierDecayAlt.P.PBI.Sm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.CutEX
theorem _root_.solution {r : ℕ} (q₀ : (Fin r → Fin r → ℂ) × Mt k (r - r)) (h₀ : (Matrix.of q₀.1).det ≠ 0) :
    MS (fun q : (Fin r → Fin r → ℂ) × Mt k (r - r) => U.mMap k r (r - r) (Matrix.of q.1) (Matrix.of q.2)) q₀ := by
  have hZ : MS (fun q : (Fin r → Fin r → ℂ) × Mt k (r - r) => Matrix.of q.1) q₀ :=
    Formalism.FourierDecayAlt.P.PBI.ms_ofC contDiffAt_fst
  have hμ : MS (fun q : (Fin r → Fin r → ℂ) × Mt k (r - r) => Matrix.of q.2) q₀ :=
    Formalism.FourierDecayAlt.P.PBI.ms_ofC contDiffAt_snd
  have hZi : MS (fun q : (Fin r → Fin r → ℂ) × Mt k (r - r) => (Matrix.of q.1)ᴴ⁻¹) q₀ :=
    ms_inv (ms_conjT hZ) (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr h₀)
  unfold U.mMap
  exact Formalism.FourierDecayAlt.P.PBI.measurable_block_three (ms_const _) (ms_const _) (ms_mul hZi (ms_const _)) (ms_const _) hμ (ms_const _)
    (ms_mul (ms_const _) hZ) (ms_const _) (ms_const _)
end Formalism.FourierDecayAlt.P.CutEX
