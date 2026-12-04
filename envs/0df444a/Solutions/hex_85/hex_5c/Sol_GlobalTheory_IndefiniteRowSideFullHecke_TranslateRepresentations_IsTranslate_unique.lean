-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations.IsTranslate.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:02:48.656968+00:00
-- url     : https://prove2.me/submissions/15f84666-8d97-41b9-80f9-fa2bf776d725

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank)
variable {V β L}
namespace GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations
namespace IsTranslate
theorem _root_.solution {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {g₀ : G0 L.Pg L.r}
    {F F₁ F₂ : Bridge.Gf V → W} (h₁ : IsTranslate V β L g₀ F F₁) (h₂ : IsTranslate V β L g₀ F F₂) : F₁ = F₂ := by
  obtain ⟨κ, hκ⟩ := h₁.1
  funext h
  rw [h₁.2 κ hκ h, h₂.2 κ hκ h]
end IsTranslate
end GlobalTheory.IndefiniteRowSideFullHecke.TranslateRepresentations
