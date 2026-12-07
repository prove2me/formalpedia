-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FinConv.positionTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:31.493016+00:00
-- url     : https://prove2.me/submissions/919626cb-a66c-463e-9b7f-7793b37f1e99

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Theorems.hex_9e.hex_1c.Thm_PositivityTheory_Rg_BcB_F_FinConv_placeTest
import Theorems.hex_6f.hex_c5.Thm_PositivityTheory_Rg_BcB_F_FinConv_ev_position
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.FinConv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.FinConv
theorem _root_.solution {S : Set (Pl E)} {φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ} (h₁ : IsTestP φ₁) (h₂ : IsTestP φ₂) :
    ∃ L : ∀ i : Slot S, Subgroup (GLw a i.pl × GLw b i.pl),
      (∀ i, IsOpen (L i : Set (GLw a i.pl × GLw b i.pl)) ∧ L i ≤ K2 a b i.pl ∧ IsHecke (L i) (sf φ₁ φ₂ i)) ∧
      ∀ᶠ i in cofinite, L i = K2 a b i.pl ∧ sf φ₁ φ₂ i = (K2 a b i.pl : Set (GLw a i.pl × GLw b i.pl)).indicator 1 := by
  obtain ⟨L₁, hL₁, e₁⟩ := placeTest h₁
  obtain ⟨L₂, hL₂, e₂⟩ := placeTest h₂
  refine ⟨slL L₁ L₂, fun i => ?_, ev_position _ (e₁.and e₂) fun i hi => ?_⟩
  · cases i with
    | inl w => exact hL₁ w.1
    | inr w => exact hL₂ w.1
  · cases i with
    | inl w => exact hi.1
    | inr w => exact hi.2
end PositivityTheory.Rg.BcB.F.FinConv
