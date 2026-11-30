-- Prove2me | solution 1 for GlobalTheory.ThA.OrbSq.pairMeas_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:19:59.440254+00:00
-- url     : https://prove2.me/submissions/d25b4afc-d5eb-438e-9e3a-21e92663832f

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_16.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrbQuotWithDensity
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_ca.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sigmaF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.OrbSq
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2
variable {k r : ℕ} (L : LocBessel k r) (Bs : B.RealPlaceData k r L.Wp L.Wq)
namespace GlobalTheory.ThA.OrbSq
theorem _root_.solution {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hS : IsStdOf L μsec Bs) {cN : ℝ}
    (hN : IsRatioN k r cN) :
    pairMeas L = ((L.κN * ENNReal.ofReal cN) * (L.κN * ENNReal.ofReal cN)) • Bs.μSS := by
  obtain ⟨-, -, -, -, h5, h6, h7, -⟩ := hS
  have := OrbJ.sigmaF Bs.haarW; have := OrbJ.sigmaF Bs.haarN; have := OrbJ.sigmaF Bs.haarW'
  have e : L.μN = (L.κN * ENNReal.ofReal cN) • Bs.μN := by
    rw [h7, ← smul_smul, ← hN.2]
    unfold LocBessel.μN haarLie
    rw [one_smul]
  unfold pairMeas B.RealPlaceData.μSS
  rw [e, ← h5, ← h6, Measure.prod_smul_right, Measure.prod_smul_right, Measure.prod_smul_right,
    Measure.prod_smul_left, smul_smul]
end GlobalTheory.ThA.OrbSq
