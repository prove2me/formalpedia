-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.atDown
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:00:05.407688+00:00
-- url     : https://prove2.me/submissions/34f3d19e-661a-4c64-8d28-34f9b9fbd9cb

import Definitions.hex_89.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_MatchOne
import Definitions.hex_86.hex_65.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_PlaceDown
import Definitions.hex_fd.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_AtDown
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3c.hex_15.Thm_UpperTheory_ConvolutionTheory_GM_matchOne
import Theorems.hex_31.hex_8a.Thm_UpperTheory_ConvolutionTheory_Loc_placeDown


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Geo (mapGL incFin galFin)
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E),
      (∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : PlacesOver E v), (∀ w' : PlacesOver E v, w' = w) → ∀ n : ℕ,
      ∃ ρ : ValueGroupWithZero (w.1.adicCompletion E), 0 < ρ ∧ ∀ φ ∈ SB (GL (Fin n) (w.1.adicCompletion E)), Function.support φ ⊆ ball n ρ →
        ∃ f ∈ SB (GL (Fin n) (v.adicCompletion F)), UpperTheory.ConvolutionTheory.GM.MatchAt σ v 1 (fun g => φ (UpperTheory.ConvolutionTheory.GM.cmp w g)) f := by
  intro F E _ _ _ _ _ _ σ hσ v w hw n
  obtain ⟨i1, i2, i3, i4, mE, mF, hE, hF, h1, h2⟩ := (UpperTheory.ConvolutionTheory.GM.matchOne F E σ n v).1
  obtain ⟨ρ, hρ, h⟩ := UpperTheory.ConvolutionTheory.Loc.placeDown F E σ hσ v w hw n mE mF hE hF
  refine ⟨ρ, hρ, fun φ ha hs => ?_⟩
  obtain ⟨f, hb, hm⟩ := h φ ha hs
  exact ⟨f, hb, @(UpperTheory.ConvolutionTheory.GM.matchOne F E σ n v).2 i1 i2 i3 i4 mE mF hE hF h1 h2 _ _ _ hm⟩
end UpperTheory.ConvolutionTheory.Loc
