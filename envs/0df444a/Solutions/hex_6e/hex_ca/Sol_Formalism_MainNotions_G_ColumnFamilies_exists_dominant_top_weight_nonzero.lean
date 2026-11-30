-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.exists_dominant_top_weight_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:04:51.270662+00:00
-- url     : https://prove2.me/submissions/5b30b252-44fa-4752-97c5-3ac53da7347d

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_02.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsDominantTopWeightNonzero
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_8f.hex_29.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3ev_domLe_eq
import Theorems.hex_48.hex_65.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3ev_evC_psi
import Theorems.hex_b6.hex_12.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3ev_ev_gen
import Theorems.hex_c0.hex_1c.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3ev_fam_li
import Theorems.hex_77.hex_34.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_DominanceOrderLemmas_domLe_refl
import Theorems.hex_6b.hex_a8.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_DominanceOrderLemmas_domLe_trans
import Theorems.hex_f5.hex_e2.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_factEV
import Theorems.hex_e2.hex_a6.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_fact_break


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
open A3ev DominanceOrderLemmas
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (k : Type) [Field k] (n N : ℕ) (isVec : ℕ → Bool) (B : ℕ → ℕ)
    (c : PathIdx n N isVec B →₀ k) (x₁ : PathIdx n N isVec B) (hx₁ : x₁ ∈ c.support) :
    ∃ μ₀, Antitone μ₀ ∧ DomLe (x₁.1.1 N) μ₀ ∧
      evC k n isVec μ₀ (c.sum fun x a => a • psiPath k isVec x.1.1 N x.1.2) ≠ 0 := by
  classical
  have hEV : FactEV := Top.factEV
  have hT : (c.support.filter fun x => DomLe (x₁.1.1 N) (x.1.1 N)).Nonempty :=
    ⟨x₁, Finset.mem_filter.2 ⟨hx₁, domLe_refl _⟩⟩
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image _
    (fun x : PathIdx n N isVec B => height (x.1.1 N)) hT
  rw [Finset.mem_filter] at hx₀
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, x₀.1.1 N = μ₀ := ⟨_, rfl⟩
  have hanti : Antitone μ₀ := hμ₀ ▸ x₀.2.1.2.1 N le_rfl
  have hd₀ : DomLe (x₁.1.1 N) μ₀ := hμ₀ ▸ hx₀.2
  refine ⟨μ₀, hanti, hd₀, fun h1 => ?_⟩
  rw [Finsupp.sum, map_sum] at h1
  simp_rw [map_smul] at h1
  have h2 : ∑ x ∈ c.support.filter (fun x => x.1.1 N = μ₀), c x • fam k x = 0 := by
    have h3 := Finset.sum_filter_of_ne (s := c.support)
      (p := fun x : PathIdx n N isVec B => x.1.1 N = μ₀)
      (f := fun x => c x • evC k n isVec μ₀ (psiPath k isVec x.1.1 N x.1.2)) ?_
    · rw [← h1, ← h3]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_filter] at hx
      rw [evC_psi k μ₀ x.2.1 x.2.2.2.1, ← hx.2, (ev_gen hEV k x.2.1 x.2.2.2.1).2]
      unfold fam
      rw [smul_eq_C_mul]
    · intro x hx hne
      have he : evC k n isVec μ₀ (psiPath k isVec x.1.1 N x.1.2) ≠ 0 :=
        fun h => hne (by rw [h, smul_zero])
      rw [evC_psi k μ₀ x.2.1 x.2.2.2.1] at he
      have hd : DomLe μ₀ (x.1.1 N) := (ev_gen hEV k x.2.1 x.2.2.2.1).1 μ₀ he
      refine domLe_eq hd ?_
      rw [← hμ₀]
      exact hmax x (Finset.mem_filter.2 ⟨hx, domLe_trans hd₀ hd⟩)
  exact (Finsupp.mem_support_iff.1 hx₀.1) (linearIndepOn_iff'.1 (fam_li fact_break k n N isVec B μ₀ hanti) _ c
    (fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2) h2 x₀
    (Finset.mem_filter.2 ⟨hx₀.1, hμ₀⟩))
end Formalism.MainNotions.G.ColumnFamilies
