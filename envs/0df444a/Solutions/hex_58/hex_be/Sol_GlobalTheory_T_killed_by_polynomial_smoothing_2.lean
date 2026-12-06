-- Prove2me | solution 2 for GlobalTheory.T.killed_by_polynomial_smoothing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:03:45.065076+00:00
-- url     : https://prove2.me/submissions/865865cc-bea7-47bd-a575-538d74681450

import Mathlib
import Definitions.hex_e8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KilledByPolynomialSmoothing
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_39.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KilledByPolynomialSmoothingStatement
import Theorems.hex_e5.hex_ba.Thm_GlobalTheory_CompanionTheory_Conc_kill_sm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [MeasurableSpace (archGroup K n)] [BorelSpace (archGroup K n)] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (β : archGroup K n → ℝ) (f : AdelicGLn.AdelicGL K n → ℂ) (r : ℕ) (p : ℂ[X]), Ker ν β → 0 < r → r < n → Continuous f →
  An.Kill r f p → An.Kill r (sm ν β f) p := by
  first | exact @GlobalTheory.CompanionTheory.Conc.kill_sm | exact GlobalTheory.CompanionTheory.Conc.kill_sm | (intros; apply GlobalTheory.CompanionTheory.Conc.kill_sm <;> assumption)
end _root_.GlobalTheory.T
