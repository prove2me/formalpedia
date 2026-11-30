-- Prove2me | solution 1 for GlobalTheory.TwLangAb.exists_finite_reps_of_twisted_lang
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:12:01.962674+00:00
-- url     : https://prove2.me/submissions/644637f0-3532-4617-9fc1-72a3fd59ef59

import Mathlib
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFixedCosetDecomposition
import Theorems.hex_07.hex_03.Thm_GlobalTheory_TwLangAb_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwLangAb
namespace GlobalTheory.TwLangAb
theorem _root_.solution : ∀ {H : Type} [Group H] (Z U : Subgroup H) (τ : H →* H) (r : ℕ),
    0 < r → (∀ z ∈ Z, τ z ∈ Z) →
    (∀ z ∈ Z, (⇑τ)^[r] z = z) → (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) → U ≤ Z → (∀ u ∈ U, τ u ∈ U) →
    (∃ G : Finset H, (∀ g ∈ G, g ∈ Z) ∧ Z ≤ Subgroup.closure ((G : Set H) ∪ (U : Set H))) →
    ∀ F : Finset H, ∃ S : Finset H, ∀ t ∈ Z, (∃ f ∈ F, ∃ u ∈ U, t⁻¹ * τ t = f * u) →
      ∃ b ∈ Z, τ b = b ∧ ∃ s ∈ S, ∃ u ∈ U, t = b * s * u := by
  intro H _ Z U τ r hr hτZ hτr hcomm hUZ hU hGex F
  obtain ⟨G, hGZ, hcl⟩ := hGex
  letI : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  let τ' : Z →* Z :=
    { toFun := fun z => ⟨τ z, hτZ z z.2⟩
      map_one' := Subtype.ext (map_one τ)
      map_mul' := fun a b => Subtype.ext (map_mul τ (a : H) (b : H)) }
  have hiter : ∀ (n : ℕ) (z : Z), (((⇑τ')^[n] z : Z) : H) = (⇑τ)^[n] (z : H) := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  let U' : Subgroup Z := U.subgroupOf Z
  let G' : Set Z := Subtype.val ⁻¹' (G : Set H)
  have hG' : G'.Finite := G.finite_toSet.preimage Subtype.val_injective.injOn
  have hle : Subgroup.closure ((G : Set H) ∪ (U : Set H)) ≤ Z :=
    (Subgroup.closure_le _).2 (Set.union_subset (fun g hg => hGZ g hg) hUZ)
  have hgen : ∀ z : Z, z ∈ Subgroup.closure (G' ∪ (U' : Set Z)) := by
    intro z
    have := Subgroup.closure_induction
      (p := fun x hx => (⟨x, hle hx⟩ : Z) ∈ Subgroup.closure (G' ∪ (U' : Set Z)))
      (fun x hx => by
        apply Subgroup.subset_closure
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Subgroup.mem_subgroupOf.2 hx))
      (one_mem _)
      (fun x y _ _ hx hy => mul_mem hx hy)
      (fun x _ hx => inv_mem hx) (hcl z.2)
    simpa using this
  let F' : Set Z := Subtype.val ⁻¹' (F : Set H)
  have hF' : F'.Finite := F.finite_toSet.preimage Subtype.val_injective.injOn
  obtain ⟨S', hS'⟩ := core τ' r hr (fun z => Subtype.ext (by rw [hiter]; exact hτr (z : H) z.2)) U'
    (fun u hu => Subgroup.mem_subgroupOf.2 (hU _ (Subgroup.mem_subgroupOf.1 hu))) G' hG' hgen F' hF'
  refine ⟨S'.image Subtype.val, ?_⟩
  rintro t ht ⟨f, hf, u, hu, hc⟩
  have hfe : f = t⁻¹ * τ t * u⁻¹ := by rw [hc, mul_inv_cancel_right]
  have hfZ : f ∈ Z := by
    rw [hfe]
    exact mul_mem (mul_mem (inv_mem ht) (hτZ t ht)) (inv_mem (hUZ hu))
  obtain ⟨b, hb, s, hs, u', hu', he⟩ := hS' ⟨t, ht⟩
    ⟨⟨f, hfZ⟩, hf, ⟨u, hUZ hu⟩, Subgroup.mem_subgroupOf.2 hu, Subtype.ext hc⟩
  exact ⟨b, b.2, congrArg Subtype.val hb, s, Finset.mem_image_of_mem _ hs, u',
    Subgroup.mem_subgroupOf.1 hu', congrArg Subtype.val he⟩
end GlobalTheory.TwLangAb
