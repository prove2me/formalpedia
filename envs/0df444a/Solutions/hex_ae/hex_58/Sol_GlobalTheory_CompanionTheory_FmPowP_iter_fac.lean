-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FmPowP.iter_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:46:39.375057+00:00
-- url     : https://prove2.me/submissions/eaf04f3b-8d92-4b2c-8c4d-fc88a444df6d

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
theorem _root_.solution {X : Type} (C : X → Prop) (T T' O : X → X) (hO : ∀ x, C x → C (O x)) (hT' : ∀ x, C x → C (T' x))
    (hfac : ∀ x, C x → T x = O (T' x)) (hcomm : ∀ x, C x → T' (O x) = O (T' x)) (m : ℕ) (x : X) (hx : C x) :
    T^[m] x = T'^[m] (O^[m] x) := by
  have hit : ∀ (f : X → X), (∀ x, C x → C (f x)) → ∀ k x, C x → C (f^[k] x) := by
    intro f hf k
    induction k with
    | zero => exact fun x hx => hx
    | succ k ih => exact fun x hx => by rw [Function.iterate_succ_apply']; exact hf _ (ih x hx)
  have hc : ∀ k y, C y → T'^[k] (O y) = O (T'^[k] y) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih y hy, hcomm _ (hit T' hT' k y hy)]
  induction m with
  | zero => rfl
  | succ m ih =>
    have hy := hit O hO m x hx
    rw [Function.iterate_succ_apply', ih, hfac _ (hit T' hT' m _ hy), Function.iterate_succ_apply' O,
      hc (m + 1) _ hy, Function.iterate_succ_apply']
end GlobalTheory.CompanionTheory.FmPowP
