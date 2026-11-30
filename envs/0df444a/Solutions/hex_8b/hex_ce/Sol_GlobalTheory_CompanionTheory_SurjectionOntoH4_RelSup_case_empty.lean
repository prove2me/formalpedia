-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.case_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:02.18775+00:00
-- url     : https://prove2.me/submissions/17f4a5b7-5c26-4f47-957f-5bd137492a85

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
import Theorems.hex_5c.hex_d9.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_enumD_injective
import Theorems.hex_d1.hex_99.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_enumD_mem
import Theorems.hex_72.hex_a1.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_sub_count_nonneg
import Theorems.hex_83.hex_5b.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_oneE_apply
import Theorems.hex_52.hex_5b.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_tdeg_sub
import Theorems.hex_35.hex_3c.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_tdeg_sum
import Theorems.hex_f7.hex_99.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_tdeg_oneE_inl
import Theorems.hex_f7.hex_e5.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_core
import Theorems.hex_e9.hex_00.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_not_Tset
import Theorems.hex_ab.hex_63.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_good_inl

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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
theorem _root_.solution {a : ℕ} (g : Gam n d) (D : {D : Finset (E n d) // D.card = a}) (hg : good g D.1)
    (hT : Tset g D.1 ⊆ ∅) :
    ∃ ω ∈ relOm K (I0 n K ∅) a, omMap (incl le_top) a ω = monW K g D := by
  have hinj := enumD_injective D
  have hval : ∀ e, (g - ∑ i, (oneE (enumD D i) : Gam n d)) e =
      g e - ∑ i, (if enumD D i = e then (1 : ℤ) else 0) := by
    intro e
    simp only [Pi.sub_apply, Finset.sum_apply, oneE_apply]
  have hnn : ∀ j, 0 ≤ (g - ∑ i, (oneE (enumD D i) : Gam n d)) (Sum.inr j) := by
    intro j
    rw [hval]
    have hj := not_Tset hT (Finset.notMem_empty j)
    exact sub_count_nonneg hinj _ _ hj.1 fun ⟨i, hi⟩ => hj.2 (hi ▸ enumD_mem D i)
  have hc : g - ∑ i, (oneE (enumD D i) : Gam n d) ∈ (cone ∅ : AddSubmonoid (Gam n d)) := by
    refine ⟨fun l => ?_, fun j _ => hnn j, Finset.sum_nonneg fun j _ => hnn j⟩
    rw [hval]
    exact sub_count_nonneg hinj _ _ (hg.1 l).1 fun ⟨i, hi⟩ => good_inl hg (hi ▸ enumD_mem D i)
  refine core g _ (fun i => oneE_mem ∅ _) hc ?_
  by_cases h : ∃ i k, enumD D i = Sum.inr k
  · obtain ⟨i, k, hk⟩ := h
    exact Or.inr ⟨i, k, Or.inl rfl, by rw [hk]⟩
  · push_neg at h
    left
    rw [tdeg_sub, tdeg_sum]
    have h0 : ∀ i, tdeg (oneE (enumD D i) : Gam n d) = 0 := by
      intro i
      rcases hi : enumD D i with l | j
      · exact tdeg_oneE_inl l
      · exact absurd hi (h i j)
    simp only [h0, Finset.sum_const_zero, sub_zero]
    exact hg.2
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
