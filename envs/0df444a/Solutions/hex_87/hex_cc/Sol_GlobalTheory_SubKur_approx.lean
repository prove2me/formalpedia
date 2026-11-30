-- Prove2me | solution 1 for GlobalTheory.SubKur.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:39:46.131198+00:00
-- url     : https://prove2.me/submissions/34819f32-8ab1-461f-9cda-49bae38f01c3

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_09.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterion
import Theorems.hex_be.hex_0f.Thm_GlobalTheory_SubKur_norm_l_pos
import Theorems.hex_14.hex_a0.Thm_GlobalTheory_SubKur_teich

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
namespace GlobalTheory.SubKur
theorem _root_.solution {N : ℕ} (hN : 0 < N) (G : Subfield ℂ_[l]) (hGc : IsClosed (G : Set ℂ_[l]))
    (hG : ∀ y ∈ G, ‖y‖ ≤ 1 → ‖y ^ (l ^ N) - y‖ ≤ ‖(l : ℂ_[l])‖) (k : ℕ) :
    ∀ x ∈ G, ‖x‖ ≤ 1 → ∃ s ∈ MaximalUnramifiedExtension l, ‖x - s‖ ≤ ‖(l : ℂ_[l])‖ ^ k := by
  induction k with
  | zero => exact fun x _ hx1 => ⟨0, (MaximalUnramifiedExtension l).zero_mem, by simpa using hx1⟩
  | succ k ih =>
    intro x hx hx1
    obtain ⟨t, htG, htK, hxt⟩ := teich N hN G hGc hG hx hx1
    have hl0 : 0 < ‖(l : ℂ_[l])‖ := norm_l_pos
    have hl0' : (l : ℂ_[l]) ≠ 0 := norm_pos_iff.1 hl0
    set x₁ := (x - t) / (l : ℂ_[l])
    have hx₁G : x₁ ∈ G := G.div_mem (G.sub_mem hx htG) (natCast_mem G l)
    have hx₁1 : ‖x₁‖ ≤ 1 := by
      rw [norm_div]; exact (div_le_one hl0).2 hxt
    obtain ⟨s₁, hs₁K, hs₁⟩ := ih x₁ hx₁G hx₁1
    refine ⟨t + (l : ℂ_[l]) * s₁, (MaximalUnramifiedExtension l).add_mem htK ((MaximalUnramifiedExtension l).mul_mem (natCast_mem (MaximalUnramifiedExtension l) l) hs₁K), ?_⟩
    have : x - (t + (l : ℂ_[l]) * s₁) = (l : ℂ_[l]) * (x₁ - s₁) := by
      simp only [x₁]; field_simp; ring
    rw [this, norm_mul, pow_succ']
    gcongr
end GlobalTheory.SubKur
