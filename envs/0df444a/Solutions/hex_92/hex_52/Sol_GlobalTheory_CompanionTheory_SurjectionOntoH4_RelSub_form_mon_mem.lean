-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_mon_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:07:31.37588+00:00
-- url     : https://prove2.me/submissions/5390a86a-00ff-47af-b15f-043f9c48c05e

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_38.hex_2d.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_term_mem
import Theorems.hex_e0.hex_69.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_tdeg_sum
import Theorems.hex_71.hex_0f.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_coord_pos
import Theorems.hex_2c.hex_01.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_form_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution (S : Finset (Fin d)) {a : ℕ} (c₀ : Gam n d) (c : Fin a → Gam n d)
    (h₀ : c₀ ∈ (cone S : AddSubmonoid (Gam n d))) (hc : ∀ i, c i ∈ (cone S : AddSubmonoid (Gam n d)))
    (ht : 1 ≤ tdeg c₀ ∨ ∃ k, 1 ≤ tdeg (c k)) :
    form K (monL K c₀) (fun k => monL K (c k)) ∈ goodSpan K n d S a := by
  rw [form_expand]
  refine Submodule.sum_mem _ fun f _ => ?_
  by_cases hf : Function.Injective f
  · by_cases hz : ∀ k, c k (f k) ≠ 0
    · refine zsmul_mem (term_mem S _ f hf ?_ ?_ ?_ ?_ ?_) _
      · exact fun l => (coord_pos c₀ c _ (h₀.1 l) fun i => (hc i).1 l).1
      · intro i l hl
        refine (coord_pos c₀ c _ (h₀.1 l) fun i => (hc i).1 l).2 i ?_
        rw [← hl]; exact hz i
      · exact fun j hj => (coord_pos c₀ c _ (h₀.2.1 j hj) fun i => (hc i).2.1 j hj).1
      · intro i j hj hl
        refine (coord_pos c₀ c _ (h₀.2.1 j hj) fun i => (hc i).2.1 j hj).2 i ?_
        rw [← hl]; exact hz i
      · rw [tdeg_add, tdeg_sum]
        have hnn : ∀ i, 0 ≤ tdeg (c i) := fun i => (hc i).2.2
        have h0 : 0 ≤ tdeg c₀ := h₀.2.2
        rcases ht with h | ⟨k, h⟩
        · have := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hnn i
          omega
        · have := Finset.single_le_sum (f := fun i => tdeg (c i)) (fun i _ => hnn i) (Finset.mem_univ k)
          omega
    · push_neg at hz
      obtain ⟨k, hk⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, zero_smul]
      exact Submodule.zero_mem _
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf
    have h0 : wedge (K := K) f = 0 :=
      (exteriorPower.ιMulti (Lr K n d) a (M := Ω[Lr K n d⁄K])).map_eq_zero_of_eq _ (congrArg dl hij) hne
    rw [h0, smul_zero, smul_zero]
    exact Submodule.zero_mem _
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
