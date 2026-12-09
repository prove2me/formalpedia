-- Prove2me | solution 1 for GlobalTheory.T.tendsto_levelZero_form_cutoff_pow_mul_of_domination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T17:39:37.203438+00:00
-- url     : https://prove2.me/submissions/9e4cb643-3808-46df-ad42-2274e8cc9439

import Mathlib
import Definitions.hex_2f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TendstoLevelZeroFormCutoffPowMulOfDomination
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TendstoLevelZeroFormCutoffPowMulOfDominationStatement
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_43.hex_32.Thm_GlobalTheory_limEvT_pow_mul_of_topDomination


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.HCXi.BesselXiIntegrable → P5.ThmPActualCpt → NFTopDomAll → ∀ Cb : ℝ, ∃ Cc : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A₀ : ℝ) (p₀ : ℕ) (χ : ℝ → ℝ) (Y : Finset ℝ) (N : ℕ), NFHyp Cb Cc p f A₀ p₀ χ N → LimEvT p χ (Formalism.FourierDecayAlt.P.TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀) Y N := by
  first | exact @GlobalTheory.limEvT_pow_mul_of_topDomination | exact GlobalTheory.limEvT_pow_mul_of_topDomination | (intros; apply GlobalTheory.limEvT_pow_mul_of_topDomination <;> assumption)
end _root_.GlobalTheory.T
