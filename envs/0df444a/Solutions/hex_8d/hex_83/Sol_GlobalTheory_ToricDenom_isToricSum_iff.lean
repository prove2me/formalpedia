-- Prove2me | solution 1 for GlobalTheory.ToricDenom.isToricSum_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:49:40.099102+00:00
-- url     : https://prove2.me/submissions/673310b3-46c2-4f12-b5f8-4a1cfaf9c646

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal
open GlobalTheory GlobalTheory.ToricDenom
namespace GlobalTheory.ToricDenom
theorem _root_.solution {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] (φ : I → E →+* ℂ) (s : ℕ) (κ : I → ℕ)
    (c : Ideal (OF E)) (χ : HChar E) (T : ℂ) :
    IsToricSum φ s κ c χ T ↔ Finite (PicO c) ∧ ∃ t : PicO c → ℂ, (∀ q, IsClassTerm φ s κ c χ q.out (t q)) ∧ T = ∑ᶠ q, t q := by
  refine and_congr_right fun _ => ⟨fun ⟨S, hS, hT⟩ => ⟨_, fun q => ⟨S q, hS q, rfl⟩, hT⟩, fun ⟨t, ht, hT⟩ => ?_⟩
  choose S hS hS' using ht
  exact ⟨S, hS, by rw [hT]; exact finsum_congr hS'⟩
end GlobalTheory.ToricDenom
