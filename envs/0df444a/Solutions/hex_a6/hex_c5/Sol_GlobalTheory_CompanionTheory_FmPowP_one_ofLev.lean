-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FmPowP.one_ofLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:57:37.663203+00:00
-- url     : https://prove2.me/submissions/652d9ce2-d4f2-4f95-8a2a-c6f2101759ed

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_2f.hex_7c.Thm_GlobalTheory_CompanionTheory_FmPowP_ofLev_sum
import Theorems.hex_bb.hex_6c.Thm_GlobalTheory_CompanionTheory_FmPowP_ofLev_actS
import Theorems.hex_9c.hex_a6.Thm_GlobalTheory_CompanionTheory_FmPowP_test_alt
import Theorems.hex_31.hex_a1.Thm_GlobalTheory_CompanionTheory_FmPowP_exists_fam
import Theorems.hex_8d.hex_e1.Thm_GlobalTheory_CompanionTheory_FmPowP_fm_self
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem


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
variable {κ : Pl E → Type} [∀ w, Fintype (κ w)] {S : Set (Pl E)} {P : Finset (Pl E)} {B : Block E}
  {e : B.κ ≃ ∀ w : P, κ w} {U₁ U₂ : ∀ w : Pl E, Subgroup (GLw B.a w × GLw B.b w)} {L : LM κ B.a B.b}
variable (hAlg : FmAlg) (hAt : FmAtP) (hCM : Tail.ConvMul) (hAct : ActAlg) (hId : ActIdem) (hS : IsSection S)
  (hP : (↑P : Set (Pl E)) ⊆ S) (hU₁ : IsLev U₁) (hU₂ : IsLev U₂) (hok : L.Ok P) (hs : ∀ w, L.s w = idem (U₁ w))
  (ht : ∀ w, L.t w = idem (U₂ w))
  (hinv : ∀ w ∈ P, ∀ x y, ∀ u ∈ U₁ w, ∀ g, L.m w x y (u * g) = L.m w x y g ∧ L.m w x y (g * u) = L.m w x y g)
include hAct hAt hId hS hP hU₁ hU₂ hok hs ht hinv
namespace GlobalTheory.CompanionTheory.FmPowP
theorem _root_.solution (v : P) (G : Unit × B.κ → H E B.a B.b → ℂ) (hG : ∀ i, OfLev S U₁ U₂ (G i)) (i : Unit × B.κ) :
    OfLev S U₁ U₂ (convF B.ν (fm S P B e (sel U₁ L {v.1})) G i) := by
  obtain ⟨p, x⟩ := i
  have hx := fm_self (e := e) hAt hId hS hP hU₁ hU₂ hok hs ht v G hG p (e x)
  rw [Equiv.symm_apply_apply] at hx
  rw [hx]
  refine ofLev_sum _ fun y _ => ?_
  obtain ⟨φ, hφ, hφv⟩ := exists_fam hU₁ hok (e x) v (e x v) y
  rw [← hφv]
  refine ofLev_actS hAct hId hS hU₁ hU₂ (test_alt hU₁ hok hs (e x)) hok.2 hφ hok.2 hs ht (hP v.2) ?_ (hG _)
  intro u hu g
  rw [hφv]
  exact (hinv v.1 v.2 _ _ u hu g).1
end GlobalTheory.CompanionTheory.FmPowP
