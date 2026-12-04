-- Prove2me | solution 1 for GlobalTheory.BaseChars.exists_chars_zmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:39.866717+00:00
-- url     : https://prove2.me/submissions/6b094834-5984-4507-ba04-830891a51460

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BaseChars
namespace GlobalTheory.BaseChars
theorem _root_.solution {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {z : K} (hz : IsPrimitiveRoot z (p * (p - 1))) :
    ∃ (ψ : AddChar (ZMod p) K) (om : (ZMod p)ˣ →* Kˣ), ψ 1 ≠ 1 ∧ Function.Injective om := by
  haveI := Fact.mk hp
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hpos : 0 < p * (p - 1) := Nat.mul_pos hp.pos hp1
  have h1 : IsPrimitiveRoot (z ^ (p - 1)) p := hz.pow hpos (mul_comm _ _)
  have h2 : IsPrimitiveRoot (z ^ p) (p - 1) := hz.pow hpos rfl
  obtain ⟨u, hu⟩ := h2.isUnit hp1.ne'
  have h3 : IsPrimitiveRoot u (p - 1) := IsPrimitiveRoot.coe_units_iff.1 (hu ▸ h2)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hog : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hou : orderOf u = p - 1 := h3.eq_orderOf.symm
  refine ⟨AddChar.zmodChar p h1.pow_eq_one, monoidHomOfForallMemZpowers hg (g' := u) (by rw [hog, hou]), ?_, ?_⟩
  · rw [AddChar.zmodChar_apply, ZMod.val_one, pow_one]
    exact h1.ne_one hp.one_lt
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
    rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen, ← orderOf_dvd_iff_zpow_eq_one, hou, ← hog] at hx
    exact orderOf_dvd_iff_zpow_eq_one.1 hx
end GlobalTheory.BaseChars
