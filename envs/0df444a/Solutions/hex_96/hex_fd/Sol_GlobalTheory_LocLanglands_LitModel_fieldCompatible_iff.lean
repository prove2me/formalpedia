-- Prove2me | solution 1 for GlobalTheory.LocLanglands.LitModel.fieldCompatible_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:23.135288+00:00
-- url     : https://prove2.me/submissions/fa3d5e89-4ca2-4d89-a656-0e8bb1efc77a

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FieldCompatibleIffWdRel
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.LitModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace GlobalTheory.LocLanglands.LitModel
theorem _root_.solution {E' Ω' : Type} [Field E'] [NumberField E'] [Field Ω'] [Algebra E' Ω'] [IsAlgClosure E' Ω']
    {A' : ValuationSubring Ω'} {w' : HeightOneSpectrum (𝓞 E')} {h' : IsPlaceOver A' w'}
    (rc : IrrGL (w.adicCompletion E) → WD h) (rc' : IrrGL (w'.adicCompletion E') → WD h') :
    FieldCompatible rc rc' ↔ ∀ φ j i, PlaceIso A w A' w' φ j i → ∀ x x', RepRel i x x' →
      ∃ (b : WDRep h (Fin x.1 → ℂ)) (b' : WDRep h' (Fin x.1 → ℂ)), WD.mk b = rc x ∧ WD.mk b' = rc' x' ∧
        b.N = b'.N ∧ ∀ (σ : Weil h) (σ' : Weil h'), WeilRel φ σ σ' → b.ρ σ = b'.ρ σ' := by
  constructor
  · rintro H φ j i P _ _ ⟨n, π, π', e, rfl, rfl, He⟩
    exact H φ j i P.mem P.ext P.cont P.loc n π π' e He
  · intro H φ j i a b c d n π π' e He
    exact H φ j i ⟨a, b, c, d⟩ _ _ ⟨n, π, π', e, rfl, rfl, He⟩
end GlobalTheory.LocLanglands.LitModel
