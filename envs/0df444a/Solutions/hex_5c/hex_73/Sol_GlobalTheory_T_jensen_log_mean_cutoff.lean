-- Prove2me | solution 1 for GlobalTheory.T.jensen_log_mean_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:29.904022+00:00
-- url     : https://prove2.me/submissions/803c60df-fdbe-4dd6-b61e-17d3c03dbae4

import Mathlib
import Definitions.hex_da.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JensenLogMeanCutoff
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_7b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JensenLogMeanCutoffStatement
import Theorems.hex_34.hex_17.Thm_GlobalTheory_HilbertSamuel_Data_ShortFamily_mean
import Theorems.hex_de.hex_29.Thm_GlobalTheory_jensen_log_mean
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_ee.hex_f7.Thm_ReciprocityTheory_L2DbarEstimates_I_cutoff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry MeasureTheory GlobalTheory.ChernReg GlobalTheory.ShFam GlobalTheory.CxPts Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {d : ℕ} (q g : (Fin d → ℂ) → ℝ), Continuous q → (∀ (t : ℝ) ξ, q (t • ξ) = t ^ 2 * q ξ) → (∀ ξ, ξ ≠ 0 → 0 < q ξ) → (∀ ξ, 1 ≤ g ξ) → MeasureTheory.Integrable (fun ξ => g ξ * GlobalTheory.ChernReg.cutoff (q ξ)) → MeasureTheory.Integrable (fun ξ => Real.log (g ξ) * GlobalTheory.ChernReg.cutoff (q ξ)) → GlobalTheory.ChernReg.mean q (fun ξ => Real.log (g ξ)) ≤ Real.log (GlobalTheory.ChernReg.mean q g) := by
  first | exact @GlobalTheory.jensen_log_mean | exact GlobalTheory.jensen_log_mean | (intros; apply GlobalTheory.jensen_log_mean <;> assumption)
end _root_.GlobalTheory.T
