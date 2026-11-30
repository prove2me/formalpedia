-- Prove2me | solution 1 for GlobalTheory.PlaceProj.exists_not_mem_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:24:20.148543+00:00
-- url     : https://prove2.me/submissions/36fc2108-e433-4438-91b0-964bc5643fbc

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
namespace GlobalTheory.PlaceProj
theorem _root_.solution {C E ι : Type} [Field C] [AddCommGroup E] [Module C E] [FiniteDimensional C E]
    (N : ι → Module.End C E) (hc : ∀ i j, Commute (N i) (N j)) (W K : Submodule C E)
    (hW : ∀ i, ∀ v ∈ W, N i v ∈ W) (hn : ∀ i, ∀ v ∈ W, ∃ k : ℕ, (N i ^ k) v = 0) (hWK : ¬ W ≤ K) :
    ∃ v ∈ W, v ∉ K ∧ ∀ i, N i v ∈ K := by
  obtain ⟨Z, ⟨hZW, hZi, hZK⟩, hmin⟩ := (IsArtinian.set_has_minimal (R := C) (M := E)
    {Z | Z ≤ W ∧ (∀ i, ∀ v ∈ Z, N i v ∈ Z) ∧ ¬ Z ≤ K} ⟨W, le_rfl, hW, hWK⟩)
  obtain ⟨v, hvZ, hvK⟩ := SetLike.not_le_iff_exists.1 hZK
  refine ⟨v, hZW hvZ, hvK, fun i => ?_⟩
  by_contra hi
  have hle : Z.map (N i) ≤ Z := by
    rintro _ ⟨z, hz, rfl⟩; exact hZi i z hz
  have heq : Z.map (N i) = Z := by
    by_contra hne
    refine hmin (Z.map (N i)) ⟨hle.trans hZW, ?_, fun h => hi (h ⟨v, hvZ, rfl⟩)⟩ (lt_of_le_of_ne hle hne)
    rintro j _ ⟨z, hz, rfl⟩
    refine ⟨N j z, hZi j z hz, ?_⟩
    exact LinearMap.congr_fun (hc i j).eq z
  have hsurj : Function.Surjective ((N i).restrict (hZi i)) := by
    rintro ⟨z, hz⟩
    rw [← heq] at hz
    obtain ⟨z', hz', h⟩ := hz
    exact ⟨⟨z', hz'⟩, Subtype.ext h⟩
  have hinj := LinearMap.injective_iff_surjective.2 hsurj
  obtain ⟨k, hk⟩ := hn i v (hZW hvZ)
  have h0 : (((N i).restrict (hZi i)) ^ k) ⟨v, hvZ⟩ = 0 := by
    rw [Module.End.pow_restrict]
    exact Subtype.ext hk
  have hinj' : Function.Injective (((N i).restrict (hZi i)) ^ k) := by
    rw [Module.End.coe_pow]; exact hinj.iterate k
  have := hinj' (h0.trans (map_zero _).symm)
  apply hvK
  have hv0 : v = 0 := congrArg Subtype.val this
  rw [hv0]; exact K.zero_mem
end GlobalTheory.PlaceProj
