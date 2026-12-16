-- Prove2me | solution 1 for GlobalTheory.T.vanishing_low_coefficient_readings_span_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:02:36.780765+00:00
-- url     : https://prove2.me/submissions/3bf8358a-7ec9-4d94-99a1-4da3fe21dbc2

import Mathlib
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_VanishingLowCoefficientReadingsSpanModels
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_VanishingLowCoefficientReadingsSpanModelsStatement
import Theorems.hex_07.hex_ca.Thm_GlobalTheory_ConjKill_mggOnto_of_rdOnto


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions GlobalTheory.ArcCM GlobalTheory.Shares
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ), InR D j → ∀ (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ), (j < D.R.m → DetectQ h.toLawsCore j ka CR Tt cc) → RdOnto h j ka → MggOnto h j CR Tt cc ka := by
  first | exact @GlobalTheory.ConjKill.mggOnto_of_rdOnto | exact GlobalTheory.ConjKill.mggOnto_of_rdOnto | (intros; apply GlobalTheory.ConjKill.mggOnto_of_rdOnto <;> assumption)
end _root_.GlobalTheory.T
