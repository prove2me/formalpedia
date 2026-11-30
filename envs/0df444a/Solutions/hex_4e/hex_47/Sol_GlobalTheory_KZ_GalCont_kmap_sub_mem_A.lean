-- Prove2me | solution 1 for GlobalTheory.KZ.GalCont.kmap_sub_mem_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:11.205493+00:00
-- url     : https://prove2.me/submissions/5a245b40-9ab0-46ab-880b-9222afd50b25

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Theorems.hex_e5.hex_b9.Thm_GlobalTheory_KZ_GalCont_kmap_sub_mem_of_ASet
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GalCont
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.GalCont
theorem _root_.solution (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (c : X.Khat l) (hc : c ∈ X.A l) (n : ℕ) :
    ∃ E : Finset Ω, ∀ s : Ω ≃ₐ[ℚ] Ω, (∀ x ∈ E, s x = x) →
      X.kmap l (X.gal s) c - c ∈ (idl l) ^ n • (⊤ : Submodule ℤ_[l] (X.Khat l)) := by
  classical
  induction hc using Submodule.span_induction with
  | mem a ha => exact kmap_sub_mem_of_ASet X l a ha n
  | zero => exact ⟨∅, fun s _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨E, hE⟩ := ha
    obtain ⟨F, hF⟩ := hb
    refine ⟨E ∪ F, fun s hs => ?_⟩
    have := Submodule.add_mem _ (hE s fun x hx => hs x (Finset.mem_union_left _ hx))
      (hF s fun x hx => hs x (Finset.mem_union_right _ hx))
    rw [map_add]
    convert this using 1
    abel
  | smul r a _ ha =>
    obtain ⟨E, hE⟩ := ha
    refine ⟨E, fun s hs => ?_⟩
    rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ r (hE s hs)
end GlobalTheory.KZ.GalCont
