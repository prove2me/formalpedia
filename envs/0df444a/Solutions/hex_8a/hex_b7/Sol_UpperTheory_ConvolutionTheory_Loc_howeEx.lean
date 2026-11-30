-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.howeEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:05.083634+00:00
-- url     : https://prove2.me/submissions/2d62a005-72fe-445b-a127-10460d945a8a

import Definitions.hex_c2.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_CondEx
import Definitions.hex_ad.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_CharDual
import Definitions.hex_7a.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_HoweConj
import Definitions.hex_ec.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_HoweEx0
import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_03.hex_f1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweEx
import Theorems.hex_ed.hex_c7.Thm_UpperTheory_V_Z_Tf_L4_charDual
import Theorems.hex_af.hex_80.Thm_UpperTheory_V_Z_Tf_L4_condEx
import Theorems.hex_b0.hex_f5.Thm_UpperTheory_V_Z_Tf_L4_howeConj
import Theorems.hex_eb.hex_38.Thm_UpperTheory_V_Z_Tf_L4_howeEx0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V), IsSmooth π → ∀ ϖ : Eˣ, valuation E (ϖ : E) = uniformizer E → GlobalTheory.LocGL.IsGeneric π → ∀ c : ℤ, ∃ a₀ : ℤ, ∀ a ≥ a₀,
      ∀ ψ : AddChar E Circle, HasConductor ψ (ϖ ^ (2 * a - c)) → howeSpace π ψ (howeSet n ϖ a c) ≠ ⊥ := by
  intro E _ _ _ _ n V _ _ π hs ϖ hϖ ⟨ψ₀, h1, h2, h3⟩ c
  obtain ⟨d, hd⟩ := UpperTheory.V.Z.Tf.L4.condEx E ϖ hϖ ψ₀ h1 h2
  obtain ⟨a₀, h⟩ := UpperTheory.V.Z.Tf.L4.howeEx0 E n V π hs ϖ hϖ ψ₀ d hd h3
  refine ⟨a₀, fun a ha ψ hψ => ?_⟩
  obtain ⟨β, hβ, e⟩ := UpperTheory.V.Z.Tf.L4.charDual E ϖ hϖ ψ₀ ψ d _ hd hψ
  refine UpperTheory.V.Z.Tf.L4.howeConj E n V π ϖ β a c _ hβ ψ₀ ψ e ?_
  rw [show c - (d - (2 * a - c)) = 2 * a - d by ring]
  exact h a ha
end UpperTheory.ConvolutionTheory.Loc
