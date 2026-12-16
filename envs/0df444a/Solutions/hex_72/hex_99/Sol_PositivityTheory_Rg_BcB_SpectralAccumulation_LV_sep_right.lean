-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.LV.sep_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:11:23.383832+00:00
-- url     : https://prove2.me/submissions/01ac7d04-8b5f-45f8-8a16-5131f9e9535f

import Definitions.hex_42.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TensorSpanEqPairSpace
import Definitions.hex_a0.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TypeBOfMemTypSp
import Theorems.hex_3d.hex_d0.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_sep_left
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.LV
theorem _root_.solution {X Y V : Type} [AddCommGroup V] [Module ℂ V] (j : V →ₗ[ℂ] (Y → ℂ)) (hj : Function.Injective j)
    (B : Submodule ℂ V) {n : ℕ} (g : Fin n → X → ℂ) (f : Fin n → V)
    (hs : ∀ x, ∃ χ ∈ B, j χ = fun y => ∑ i, g i x * j (f i) y) :
    ∃ f' : Fin n → V, (∀ i, f' i ∈ B) ∧ ∀ x y, ∑ i, g i x * j (f i) y = ∑ i, g i x * j (f' i) y := by
  obtain ⟨f', hf', e⟩ := sep_left (X := Y) (Y := X) j hj B f g fun x => by
    obtain ⟨χ, hχ, e⟩ := hs x
    exact ⟨χ, hχ, by rw [e]; funext y; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩
  refine ⟨f', hf', fun x y => ?_⟩
  have := e y x
  calc ∑ i, g i x * j (f i) y = ∑ i, j (f i) y * g i x := Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ i, j (f' i) y * g i x := this
    _ = _ := Finset.sum_congr rfl fun i _ => mul_comm _ _
end PositivityTheory.Rg.BcB.SpectralAccumulation.LV
