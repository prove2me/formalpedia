-- Prove2me | solution 1 for GlobalTheory.IntTerm.exists_term_plane
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:30:35.364995+00:00
-- url     : https://prove2.me/submissions/d76a13b6-ea23-4b68-97d2-69eb04f12a64

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_b8.hex_71.Thm_GlobalTheory_IntTerm_Term_exists_generic
import Theorems.hex_c5.hex_e6.Thm_GlobalTheory_IntTerm_Term_inS_props
import Theorems.hex_95.hex_92.Thm_GlobalTheory_SgGlob_Inhab_gq_zero
import Theorems.hex_60.hex_e5.Thm_GlobalTheory_SgGlob_Inhab_inhabitants
import Theorems.hex_2f.hex_20.Thm_GlobalTheory_SgGlob_Inhab_mem_genConf_zero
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
theorem solution (σ : E →+* E) (hσ : ∀ x, σ (σ x) = x) {g : ℕ} (hg : g ≠ 0) :
    ∃ t : Term (r := 0) σ !![1, 0; 0, -1] (1 + 2 * g) g !![0; 1], t.generic ∧ t.G = (g : E) ^ 2 ∧ ¬ t.inS := by
  have hG : Gq (r := 0) σ 1 (1 + 2 * g) !![-1 - (g : E)] ≠ 0 := by
    rw [Inhab.gq_zero]; exact pow_ne_zero _ (Nat.cast_ne_zero.2 hg)
  obtain ⟨t, -, h1, h2⟩ := Term.exists_generic hσ (Inhab.inhabitants σ hg).1.1 hg (Inhab.mem_genConf_zero σ hg) hG
  exact ⟨t, h1, h2.trans (Inhab.gq_zero σ g),
    fun h => h1.1 (h.props (Inhab.mem_genConf_zero σ hg).2.1.1 (map_one σ)).2.2.1⟩
