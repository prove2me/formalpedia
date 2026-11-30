-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKeyRes.fixed_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:41:16.656135+00:00
-- url     : https://prove2.me/submissions/ee30c6fc-ca21-4783-9842-b32688ae28f1

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_5d.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyRes2
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
open RowTiePKey
variable {k : Type} [Field k]
namespace Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] [CharP k p] (a : k) (ha : a ^ p = a) : ∃ i : ℕ, a = i := by
  classical
  let φ : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  have hφ : Function.Injective φ := φ.injective
  have hp1 : 1 < p := hp.out.one_lt
  have hP : (X ^ p - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hp1
  have hroot : ∀ b : k, b ^ p = b → b ∈ (X ^ p - X : k[X]).roots.toFinset := by
    intro b hb
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    simp [hb]
  by_contra hne
  push_neg at hne
  have hnotin : a ∉ Finset.univ.image φ := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    apply hne i.val
    rw [← hi]
    simp [φ]
  have hsub : insert a (Finset.univ.image φ) ⊆ (X ^ p - X : k[X]).roots.toFinset := by
    intro b hb
    rcases Finset.mem_insert.1 hb with hb | hb
    · rw [hb]; exact hroot _ ha
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hb
      rw [← hi]
      apply hroot
      rw [← map_pow, ZMod.pow_card]
  have h1 := Finset.card_le_card hsub
  have h3 : (insert a (Finset.univ.image φ)).card = p + 1 := by
    first
    | rw [Finset.card_insert_of_notMem hnotin, Finset.card_image_of_injective _ hφ, Finset.card_univ,
        ZMod.card]
    | rw [Finset.card_insert_of_not_mem hnotin, Finset.card_image_of_injective _ hφ, Finset.card_univ,
        ZMod.card]
  rw [h3] at h1
  have h2 : (X ^ p - X : k[X]).roots.toFinset.card ≤ p := by
    calc (X ^ p - X : k[X]).roots.toFinset.card ≤ Multiset.card (X ^ p - X : k[X]).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (X ^ p - X : k[X]).natDegree := Polynomial.card_roots' _
      _ = p := FiniteField.X_pow_card_sub_X_natDegree_eq k hp1
  omega
end Formalism.L2.FormalSeriesBounds.RowTiePKeyRes
