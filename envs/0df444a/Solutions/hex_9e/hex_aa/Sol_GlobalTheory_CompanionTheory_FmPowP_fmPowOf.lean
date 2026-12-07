-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FmPowP.fmPowOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:08:29.393883+00:00
-- url     : https://prove2.me/submissions/80db5dcc-b3c5-499e-a55b-2115963c2fcd

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_cf.hex_92.Thm_GlobalTheory_CompanionTheory_FmPowP_main_unit
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA
open scoped Classical
attribute [local instance] borelG borelF borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FmPowP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.FmPowP
theorem _root_.solution : PositivityTheory.Rg.BcB.F.FA.FmPowOf := by
  intro hAlg hAt hCM hAct hId E _ _ _ κ _ S P B e hS hP U₁ U₂ L A F m hU₁ hU₂ hok hs ht hinv hF hT w₀
  have hne : ∃ i, (convF B.ν (fm S P B e L))^[m] F i ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hT (funext hc)
  obtain ⟨⟨p, x⟩, hx⟩ := hne
  let sl : (A × B.κ → H E B.a B.b → ℂ) → (Unit × B.κ → H E B.a B.b → ℂ) := fun F' i => F' (p, i.2)
  have hsl : ∀ k (F' : A × B.κ → H E B.a B.b → ℂ),
      sl ((convF B.ν (fm S P B e L))^[k] F') = (convF B.ν (fm S P B e L))^[k] (sl F') := by
    intro k F'
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  have hne' : (convF B.ν (fm S P B e L))^[m] (sl F) ≠ 0 := by
    rw [← hsl]
    intro h0
    exact hx (congrFun h0 ((), x))
  obtain ⟨y, hy⟩ := main_unit hAlg hAt hCM hAct hId hS hP hU₁ hU₂ hok hs ht hinv (sl F) (fun i => hF _) m hne' w₀
  exact ⟨p, y, hy⟩
end GlobalTheory.CompanionTheory.FmPowP
