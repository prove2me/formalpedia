-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.term_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:10:05.806313+00:00
-- url     : https://prove2.me/submissions/d2a265b5-0c7a-45b7-935b-a4ae186f4a7a

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage
import Theorems.hex_a5.hex_21.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_count_none
import Theorems.hex_72.hex_a1.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_sub_count_nonneg
import Theorems.hex_7c.hex_c6.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_wv_apply
import Theorems.hex_52.hex_5b.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_tdeg_sub
import Theorems.hex_35.hex_3c.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_tdeg_sum
import Theorems.hex_33.hex_d6.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_tdeg_wv
import Theorems.hex_f7.hex_e5.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_core
import Theorems.hex_e9.hex_00.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_not_Tset
import Theorems.hex_ab.hex_63.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSup_good_inl
import Theorems.hex_42.hex_82.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_wv_mem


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
theorem _root_.solution {S : Finset (Fin d)} {k : Fin d} (hk : k ∈ S) {a : ℕ} (g : Gam n d) (D : Finset (E n d))
    (hg : good g D) (hT : Tset g D ⊆ S) (f : Fin a → E n d) (hf : ∀ i, f i ∈ D ∨ f i = Sum.inr k) :
    ∃ ω ∈ relOm K (I0 n K S) a, omMap (incl le_top) a ω =
      monL K g • exteriorPower.ιMulti (Lr K n d) a fun i => lam K (wv k (f i)) := by
  by_cases hinj : Function.Injective f
  · have key : ∀ e, e ≠ Sum.inr k → 0 ≤ g e → ((∃ i, f i = e) → 1 ≤ g e) →
        0 ≤ (g - ∑ i, (wv k (f i) : Gam n d)) e := by
      intro e hne h0 h1
      have h2 : (g - ∑ i, (wv k (f i) : Gam n d)) e = g e - ∑ i, (if f i = e then (1 : ℤ) else 0) := by
        simp only [Pi.sub_apply, Finset.sum_apply, wv_apply _ _ hne]
      rw [h2]
      exact sub_count_nonneg hinj _ _ h0 h1
    have hmem : ∀ e, e ≠ Sum.inr k → ∀ i, f i = e → e ∈ D := by
      intro e hne i hi
      rcases hf i with h | h
      · exact hi ▸ h
      · exact absurd (hi.symm.trans h) hne
    have ht : tdeg (g - ∑ i, (wv k (f i) : Gam n d)) =
        tdeg g - ∑ i, (if f i = Sum.inr k then (1 : ℤ) else 0) := by
      rw [tdeg_sub, tdeg_sum]
      simp only [tdeg_wv]
    have hc : g - ∑ i, (wv k (f i) : Gam n d) ∈ (cone S : AddSubmonoid (Gam n d)) := by
      refine ⟨fun l => ?_, fun j hj => ?_, ?_⟩
      · exact key _ (by simp) (hg.1 l).1 fun ⟨i, hi⟩ => good_inl hg (hmem _ (by simp) i hi)
      · have hjk : j ≠ k := fun h => hj (h ▸ hk)
        have hne : (Sum.inr j : E n d) ≠ Sum.inr k := fun h => hjk (Sum.inr.inj h)
        have h1 := not_Tset hT hj
        exact key _ hne h1.1 fun ⟨i, hi⟩ => h1.2 (hmem _ hne i hi)
      · rw [ht]
        have h1 := hg.2
        exact sub_count_nonneg hinj _ _ (by omega) fun _ => h1
    refine core g _ (fun i => wv_mem hk _) hc ?_
    by_cases h : ∃ i, f i = Sum.inr k
    · obtain ⟨i, hi⟩ := h
      exact Or.inr ⟨i, k, Or.inr hk, by rw [hi]; simp [wv]⟩
    · push_neg at h
      left
      rw [ht, count_none h, sub_zero]
      exact hg.2
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, (exteriorPower.ιMulti (Lr K n d) a (M := Ω[Lr K n d⁄K])).map_eq_zero_of_eq _
      (by simp only [hij]) hne, smul_zero]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
