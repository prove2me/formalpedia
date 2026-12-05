-- Prove2me | solution 1 for GlobalTheory.T.smoothing_lipschitz_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:47:44.829184+00:00
-- url     : https://prove2.me/submissions/aa258c21-d9e2-47c2-953b-598e39c4a50c

import Mathlib
import Definitions.hex_08.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingLipschitzBound
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_a0.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingLipschitzBoundStatement
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_CompanionTheory_Conc_sm_lip_of_sq_zero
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
theorem solution : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [MeasurableSpace (archGroup K n)] [BorelSpace (archGroup K n)] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] (β : archGroup K n → ℝ), Ker ν β → ∀ R : ℝ, ∃ (Q₀ : Set (AdelicGLn.AdelicGL K n)) (C : ℝ), IsCompact Q₀ ∧ 0 ≤ C ∧
  ∀ (f : AdelicGLn.AdelicGL K n → ℂ), Continuous f → ∀ g (Y : ArchMatrix K n) (M : ℝ), Y * Y = 0 → ‖Y‖ ≤ R → (∀ q ∈ Q₀, ‖f (g * q)‖ ≤ M) →
    ‖sm ν β f (g * CuspidalSpectrum.archExp Y) - sm ν β f g‖ ≤ C * ‖Y‖ * M := by
  first | exact @GlobalTheory.CompanionTheory.Conc.sm_lip_of_sq_zero | exact GlobalTheory.CompanionTheory.Conc.sm_lip_of_sq_zero | (intros; apply GlobalTheory.CompanionTheory.Conc.sm_lip_of_sq_zero <;> assumption)
