-- Prove2me | solution 1 for GlobalTheory.Published.PoitouTate.Model.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:49:18.290497+00:00
-- url     : https://prove2.me/submissions/15f89d1f-ebbe-4488-995c-cc29bce320ed

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
import Theorems.hex_8f.hex_7d.Thm_GlobalTheory_Published_PoitouTate_Model_exists_containsAbove
import Theorems.hex_f5.hex_70.Thm_GlobalTheory_Published_PoitouTate_contAction_charRep
import Theorems.hex_2a.hex_a3.Thm_GlobalTheory_Published_PoitouTate_exists_lift_cycMod
import Theorems.hex_d6.hex_31.Thm_ReciprocityTheory_Gal_isPlaceOver_placeOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model
namespace GlobalTheory.Published.PoitouTate.Model
theorem _root_.solution (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (l : ℕ) [hl : Fact l.Prime] (r : ℕ) :
    ∃ ζ : Ω, IsPrimitiveRoot ζ (l ^ r) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ContainsAbove S l ∧
    ∃ Av : S → ValuationSubring Ω, (∀ v, IsPlaceOver (Av v) v.1) ∧
    ∃ μ : GS Ω (S : Set (HeightOneSpectrum (𝓞 F))) →* (ZMod (l ^ r))ˣ,
      μ.comp (toGS Ω _) = cycMod F Ω l r ∧ ContAction (charRep μ) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NeZero ((l : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr hl.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ r)
  obtain ⟨S, hS⟩ := exists_containsAbove F l
  obtain ⟨μ, hμ⟩ := exists_lift_cycMod (Ω := Ω) (r := r) hS
  exact ⟨ζ, hζ, S, hS, fun v => placeOf Ω v.1, fun v => isPlaceOver_placeOf Ω v.1, μ, hμ,
    contAction_charRep hμ⟩
end GlobalTheory.Published.PoitouTate.Model
