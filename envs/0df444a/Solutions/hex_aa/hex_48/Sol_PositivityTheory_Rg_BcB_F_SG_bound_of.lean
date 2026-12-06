-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.SG.bound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:32:53.884015+00:00
-- url     : https://prove2.me/submissions/931a753b-3a4b-45e4-98a6-24907517afd8

import Definitions.hex_c9.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupExOf
import Definitions.hex_18.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupG
import Theorems.hex_4a.hex_c6.Thm_PositivityTheory_Rg_BcB_F_SG_boundAt_of
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.SG
open PositivityTheory.Rg.BcB.F
variable {ι : Type} [Fintype ι] [Nonempty ι] {H : ι → Type} [∀ s, NormedAddCommGroup (H s)]
  [∀ s, InnerProductSpace ℂ (H s)] [∀ s, CompleteSpace (H s)] {d : ℕ}
local notation "Vd" => EuclideanSpace ℂ (Fin d)
namespace PositivityTheory.Rg.BcB.F.SG
theorem _root_.solution {Γ : Type} (gen : Γ → Prod' H d) (a₀ : Γ) (β : ∀ s, H s →L[ℂ] H s) (m : ℕ) (u : Vd →L[ℂ] Vd)
    (h : ∀ a ∈ StarAlgebra.adjoin ℂ (Set.range gen), (∃ b ∈ StarAlgebra.adjoin ℂ (Set.range gen), a = b * gen a₀) →
      ∃ (t : ι → ℕ → ℂ) (j : ℕ), TraceSplit u a t ∧ BlockBound β m a t j) :
    ∀ a ∈ StarAlgebra.adjoin ℂ (Set.range gen), (∃ b ∈ StarAlgebra.adjoin ℂ (Set.range gen), a = b * gen a₀) →
      BoundAt β m u a := by
  intro a ha hb
  obtain ⟨t, j, h1, h2⟩ := h a ha hb
  exact boundAt_of β m u a t j h1 h2
end PositivityTheory.Rg.BcB.F.SG
