-- Prove2me | solution 1 for GlobalTheory.T.topVector_add_smul_compactCoefficients
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:40:30.858782+00:00
-- url     : https://prove2.me/submissions/c8d1b311-4068-4ea9-826b-72e795c50fc3

import Mathlib
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopVectorAddSmulCompactCoefficients
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_30.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopVectorAddSmulCompactCoefficientsStatement
import Theorems.hex_f4.hex_8a.Thm_GlobalTheory_TopVec_tv_add_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.TopVec Filter Topology MeasureTheory
set_option maxHeartbeats 1000000
theorem solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (Cb : ℝ) (a : ℂ) (H₁ H₂ : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (w : List C.Letter) (c : Fin (P.r + 1) → ℂ), KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → KB.CutWord P p.l0 w → KB.CptCoef p.T.base H₁ → KB.CptCoef p.T.base H₂ → tv p (H₁ + a • H₂) w c = tv p H₁ w c + a • tv p H₂ w c := by
  first | exact @GlobalTheory.TopVec.tv_add_smul | exact GlobalTheory.TopVec.tv_add_smul | (intros; apply GlobalTheory.TopVec.tv_add_smul <;> assumption)
