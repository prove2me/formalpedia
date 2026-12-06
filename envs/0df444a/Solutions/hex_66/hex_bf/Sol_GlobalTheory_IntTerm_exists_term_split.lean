-- Prove2me | solution 1 for GlobalTheory.IntTerm.exists_term_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:43:39.009269+00:00
-- url     : https://prove2.me/submissions/a8d2d7f1-298b-4e01-9dfc-b3f814816f04

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_c3.hex_6b.Thm_GlobalTheory_IntTerm_Term_existsUnique_isId
import Theorems.hex_b8.hex_71.Thm_GlobalTheory_IntTerm_Term_exists_generic
import Theorems.hex_8d.hex_47.Thm_GlobalTheory_SgGlob_Inhab_exists_different_pair
import Theorems.hex_56.hex_97.Thm_GlobalTheory_SgGlob_Inhab_gq_one
import Theorems.hex_2f.hex_67.Thm_GlobalTheory_SgGlob_Inhab_isHermU_splitJ
import Theorems.hex_0d.hex_23.Thm_GlobalTheory_SgGlob_Inhab_mem_genConf_one
import Theorems.hex_2c.hex_00.Thm_GlobalTheory_SgGlob_Inhab_norm_add_norm_ne_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E] [NumberField E]
theorem solution (σ : E →+* E) (hσ : ∀ x, σ (σ x) = x) (τ : E →+* ℂ)
    (hτ : ∀ x, τ (σ x) = starRingEnd ℂ (τ x)) {g : ℕ} (hg : g ≠ 0) :
    (∃ t : Term σ (Inhab.splitJ E) (1 + 2 * g) g (Inhab.splitP E), t.generic) ∧
      ∃ t : Term σ (Inhab.splitJ E) 1 g (Inhab.splitP E), t.isId := by
  obtain ⟨a, b, ha, hab⟩ := Inhab.exists_different_pair E
  have h := Inhab.mem_genConf_one σ hσ hg hab
  obtain ⟨t, -, h1, -⟩ := Term.exists_generic hσ (Inhab.isHermU_splitJ σ) hg h (by
    rw [Inhab.gq_one σ hσ]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hg))
      (Inhab.norm_add_norm_ne_zero σ τ hτ (by simpa using ha) _)))
  obtain ⟨t', h2, -⟩ := Term.existsUnique_isId (g := g) h.2.1.1 t.col
  exact ⟨⟨t, h1⟩, t', h2.2⟩
