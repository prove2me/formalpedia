-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM.conj_uw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:58:21.650608+00:00
-- url     : https://prove2.me/submissions/c4e4802d-3616-4171-ac1e-47c777e3c21e

import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Definitions.hex_32.hex_b1.Def_Lemmata_GeneralBFactSecondAltForm_Imports
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Theorems.hex_f6.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLAM_inv_mul_uh
import Theorems.hex_4a.hex_af.Thm_Formalism_FourierDecayAlt_P_FrameEntries_inv_mul_uh
import Theorems.hex_a5.hex_b4.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mulVec_uh
import Theorems.hex_37.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_inv_mul_uh
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
open Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx8
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {g : Q.Mx k r} (hg : g ∈ Q.Glev k r (Fin.last r))
    {h' : Q.Mx k r} (hh' : h' ∈ UWset k r z') (hy : h' *ᵥ (g⁻¹ *ᵥ z) = g⁻¹ *ᵥ z) :
    g * h' * g⁻¹ ∈ UWset k r z := by
  have hginv : g⁻¹ * g = 1 := inv_mul_uh hg.1
  have hgi : g⁻¹ ∈ UH (Hpk k r) := WeylGroupFacts.uh_inv hg.1
  refine ⟨WeylGroupFacts.uh_mul (WeylGroupFacts.uh_mul hg.1 hh'.1) hgi, fun c => ?_, ?_⟩
  · have hc := hg.2 c (by simp)
    have i1 : g⁻¹ *ᵥ bvec (eI k r c) = bvec (eI k r c) := by
      conv_lhs => rw [← hc.1]
      rw [Matrix.mulVec_mulVec, hginv, Matrix.one_mulVec]
    have i2 : g⁻¹ *ᵥ bvec (esI k r c) = bvec (esI k r c) := by
      conv_lhs => rw [← hc.2]
      rw [Matrix.mulVec_mulVec, hginv, Matrix.one_mulVec]
    constructor
    · rw [← Matrix.mulVec_mulVec, i1, ← Matrix.mulVec_mulVec, (hh'.2.1 c).1, hc.1]
    · rw [← Matrix.mulVec_mulVec, i2, ← Matrix.mulVec_mulVec, (hh'.2.1 c).2, hc.2]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, inv_mulVec_uh hg.1]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLAM
