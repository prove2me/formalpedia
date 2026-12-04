-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.exists_complex_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:29:01.313669+00:00
-- url     : https://prove2.me/submissions/83a2e0ac-a911-4698-9e0c-b5ec34438082

import Mathlib
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.ToricDistribution
namespace GlobalTheory.ToricDistribution
theorem _root_.solution {Γ K : Type} [Group Γ] [Field K] (ι : ℂ →+* K) (ψ : Γ →* Kˣ) {m : ℕ} (hm : m ≠ 0)
    (h : ∀ x, ψ x ^ m = 1) : ∃ r : Γ →* ℂˣ, ∀ x, ι (r x) = ψ x := by
  have : NeZero m := ⟨hm⟩
  have hζ := Complex.isPrimitiveRoot_exp m hm
  have h1 : ∀ x, ∃ z : ℂˣ, ι z = ψ x := fun x => by
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one (ξ := (ψ x : K))
      (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one])
    exact ⟨Units.mk0 _ (pow_ne_zero i (hζ.ne_zero hm)), by rw [Units.val_mk0, map_pow, hi]⟩
  choose f hf using h1
  exact ⟨MonoidHom.mk' f fun x y => Units.ext (ι.injective (by
    rw [Units.val_mul, map_mul ι, hf, hf, hf, map_mul, Units.val_mul])), hf⟩
end GlobalTheory.ToricDistribution
