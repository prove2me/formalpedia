-- Prove2me | solution 1 for GlobalTheory.T.sum_adelicReading_eq_of_two_baseChange_decomps_on_cover
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:41:30.020662+00:00
-- url     : https://prove2.me/submissions/1530dc56-c5ed-47cf-9baf-382f0b7b1780

import Mathlib
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumAdelicReadingEqOfTwoBaseChangeDecompsOnCover
import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_05.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumAdelicReadingEqOfTwoBaseChangeDecompsOnCoverStatement
import Theorems.hex_b3.hex_b8.Thm_GlobalTheory_CoverBCRead_phiJ_sum_eq_of_isBC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : CoreJ D) (j : ℕ) (σ : T.Q.c.F →+* ℂ) (C : Cover T j σ), C.σ₂.comp C.inc = σ → ∀ (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ) (m m' : ℕ) (x : Fin m → C.c'.F) (f : Fin m → T.R j) (as : Fin m' → C.c'.F) (fs : Fin m' → T.R j), (∀ b, f b ∈ sec (T.Q.Xo j) T.Q.c a n) → IsBC C.hle (∑ b, x b • GlobalTheory.FieldBC.rulBC C.hle (f b)) as fs → ∑ b, C.σ₂ (C.d.eF (x b)) • T.phiJ j σ a (f b) = ∑ i, C.σ₂ (C.d.eF (as i)) • T.phiJ j σ a (fs i) := by
  first | exact @GlobalTheory.CoverBCRead.phiJ_sum_eq_of_isBC | exact GlobalTheory.CoverBCRead.phiJ_sum_eq_of_isBC | (intros; apply GlobalTheory.CoverBCRead.phiJ_sum_eq_of_isBC <;> assumption)
