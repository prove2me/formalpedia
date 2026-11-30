-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.ind_mul_sub_mem_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:35.713466+00:00
-- url     : https://prove2.me/submissions/2ab7273f-3cb2-4a5f-843f-d4baf8f34085

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_6a.hex_23.Thm_GlobalTheory_PrinTwo_Dilation_exists_cover
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_PrinTwo_Dilation_pairwiseDisjoint_of_cover
import Theorems.hex_ef.hex_8b.Thm_GlobalTheory_PrinTwo_Dilation_card_mul_nabs
import Theorems.hex_bd.hex_34.Thm_GlobalTheory_PrinTwo_Dilation_indicator_sub_ind_mem
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution {b : kˣ} (hb : valuation k (b : k) ≤ 1) (t : kˣ) :
    ind (b * t) - ((nabs k b : ℝ) : ℂ) • ind t ∈ elemSpan k := by
  classical
  have hst : valuation k ((b * t : kˣ) : k) ≤ valuation k (t : k) := by
    rw [Units.val_mul, map_mul]; exact mul_le_of_le_one_left' hb
  obtain ⟨Q, hQ, hU⟩ := exists_cover (b * t) t hst
  have hN := card_mul_nabs hQ hU
  have hN' : (Q.card : ℂ) * ((nabs k b : ℝ) : ℂ) = 1 := by exact_mod_cast hN
  have hQ' : ∀ B ∈ Q, ∃ c : k, B = ball c (b * t) := fun B hB => by
    obtain ⟨c, -, h⟩ := hQ B hB; exact ⟨c, h⟩
  have hsum : ind t = ∑ B ∈ Q, B.indicator (1 : k → ℂ) := by
    funext x
    rw [Finset.sum_apply, ind, hU]
    exact Finset.indicator_biUnion_apply Q id (pairwiseDisjoint_of_cover hQ') x
  have hmem : ind t - (Q.card : ℂ) • ind (b * t) ∈ elemSpan k := by
    have : ind t - (Q.card : ℂ) • ind (b * t) = ∑ B ∈ Q, (B.indicator (1 : k → ℂ) - ind (b * t)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← hsum, Nat.cast_smul_eq_nsmul]
    rw [this]
    refine Submodule.sum_mem _ fun B hB => ?_
    obtain ⟨c, rfl⟩ := hQ' B hB
    exact indicator_sub_ind_mem c _
  have : ind (b * t) - ((nabs k b : ℝ) : ℂ) • ind t =
      (-((nabs k b : ℝ) : ℂ)) • (ind t - (Q.card : ℂ) • ind (b * t)) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(ind (b * t) x)) * hN'
  rw [this]
  exact Submodule.smul_mem _ _ hmem
end GlobalTheory.PrinTwo.Dilation
