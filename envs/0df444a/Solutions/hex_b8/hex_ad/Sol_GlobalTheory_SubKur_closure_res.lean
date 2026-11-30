-- Prove2me | solution 1 for GlobalTheory.SubKur.closure_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:16.018824+00:00
-- url     : https://prove2.me/submissions/e57bced5-1e62-452c-a79a-4ed39c540cc0

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_09.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterion
import Theorems.hex_5b.hex_de.Thm_GlobalTheory_SubKur_norm_sub_le_max
import Theorems.hex_fb.hex_c9.Thm_GlobalTheory_SubKur_norm_pow_sub_pow_le
import Theorems.hex_b4.hex_5f.Thm_GlobalTheory_SubKur_norm_l_lt_one
import Theorems.hex_be.hex_0f.Thm_GlobalTheory_SubKur_norm_l_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubKur
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM Filter Topology
variable {l : ℕ} [Fact l.Prime]
variable (F : Subfield ℂ_[l]) (N : ℕ)
namespace GlobalTheory.SubKur
theorem _root_.solution (h1 : ∀ x ∈ F, ‖x‖ < 1 → ‖x‖ ≤ ‖(l : ℂ_[l])‖)
    (h2 : ∀ x ∈ F, ‖x‖ ≤ 1 → ‖x ^ (l ^ N) - x‖ < 1) :
    ∀ y ∈ F.topologicalClosure, ‖y‖ ≤ 1 → ‖y ^ (l ^ N) - y‖ ≤ ‖(l : ℂ_[l])‖ := by
  intro y hy hy1
  obtain ⟨y', hy'F, hyy'⟩ := Metric.mem_closure_iff.1 hy _ (norm_l_pos (l := l))
  rw [dist_eq_norm] at hyy'
  have hl1 := (norm_l_lt_one (l := l)).le
  have hy'1 : ‖y'‖ ≤ 1 := by
    have : y' = y - (y - y') := by ring
    rw [this]
    exact (norm_sub_le_max _ _).trans (max_le hy1 (hyy'.le.trans hl1))
  have hF : ‖y' ^ (l ^ N) - y'‖ ≤ ‖(l : ℂ_[l])‖ :=
    h1 _ (F.sub_mem (F.pow_mem hy'F _) hy'F) (h2 y' hy'F hy'1)
  have hP : ‖y ^ (l ^ N) - y' ^ (l ^ N)‖ ≤ ‖(l : ℂ_[l])‖ :=
    (norm_pow_sub_pow_le hy1 hy'1 _).trans hyy'.le
  have : y ^ (l ^ N) - y = (y ^ (l ^ N) - y' ^ (l ^ N)) + ((y' ^ (l ^ N) - y') - (y - y')) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP
    ((norm_sub_le_max _ _).trans (max_le hF hyy'.le)))
end GlobalTheory.SubKur
