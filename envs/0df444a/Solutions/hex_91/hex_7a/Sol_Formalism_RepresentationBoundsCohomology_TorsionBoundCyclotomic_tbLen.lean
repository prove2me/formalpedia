-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.tbLen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:29:11.752088+00:00
-- url     : https://prove2.me/submissions/5ae3887b-1cb7-43ed-9749-6494e10449d7

import Definitions.hex_8c.hex_59.Def_Formalism_WachLatticeTwists_HodgeTateChains_XiAdicFiltrationData
import Definitions.hex_8a.hex_84.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_SubmoduleLengthBoundStatement
import Definitions.hex_d5.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CycLen
import Theorems.hex_7e.hex_5d.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_cyc_len
import Theorems.hex_8c.hex_45.Thm_Formalism_NG_IdempotentNormalFormsLenFacts_length_quot_span
import Theorems.hex_fc.hex_ab.Thm_Formalism_RepresentationBoundsCohomology_submoduleLengthBound_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module IsDiscreteValuationRing
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatTBLen := by
  intro O _ _ _ n _ Q Cy _ _ _ _ ι π hι hex ⟨c0, hc0⟩ N ℓ c hN
  let N1 : Submodule O (n → Formalism.NG.KO O) := N.comap ι
  have hN1 : ∀ x ∈ N1, ((ℓ : O) ^ c) • x = 0 := by
    intro x hx
    apply hι
    rw [map_smul, map_zero]
    exact hN _ hx
  have hl1 := Formalism.RepresentationBoundsCohomology.submoduleLengthBound_statement O n N1 ℓ c hN1
  let f : N1 →ₗ[O] N := (ι.comp N1.subtype).codRestrict N (fun x => x.2)
  let πN : N →ₗ[O] Cy := π.comp N.subtype
  let g : N →ₗ[O] LinearMap.range πN := πN.rangeRestrict
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply hι
    exact congrArg Subtype.val hxy
  have hg : Function.Surjective g := LinearMap.surjective_rangeRestrict _
  have hfg : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      have hx' : π x.1 = 0 := congrArg Subtype.val hx
      obtain ⟨t, ht⟩ := (hex _).1 hx'
      exact ⟨⟨t, by show ι t ∈ N; rw [ht]; exact x.2⟩, Subtype.ext ht⟩
    · rintro ⟨t, rfl⟩
      apply Subtype.ext
      exact (hex _).2 ⟨t.1, rfl⟩
  have hadd := Module.length_eq_add_of_exact f g hf hg hfg
  have hl2 : Module.length O (LinearMap.range πN) ≤ Module.length O (O ⧸ Ideal.span {(ℓ : O) ^ c}) := by
    apply cyc_len O Cy c0 hc0
    rintro _ ⟨x, rfl⟩
    rw [← map_smul]
    have : ((ℓ : O) ^ c) • x = 0 := Subtype.ext (hN _ x.2)
    rw [this, map_zero]
  have hl3 : Module.length O (O ⧸ Ideal.span {(ℓ : O) ^ c})
      = (c : ℕ∞) * Module.length O (O ⧸ Ideal.span {(ℓ : O)}) := by
    rw [Formalism.NG.IdempotentNormalFormsLenFacts.length_quot_span, Formalism.NG.IdempotentNormalFormsLenFacts.length_quot_span, addVal_pow, nsmul_eq_mul]
  rw [hadd, add_mul, one_mul]
  exact add_le_add hl1 (hl3 ▸ hl2)
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
