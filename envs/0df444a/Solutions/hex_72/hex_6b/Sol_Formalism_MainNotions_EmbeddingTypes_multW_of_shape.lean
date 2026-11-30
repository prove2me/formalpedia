-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.multW_of_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:19:24.944646+00:00
-- url     : https://prove2.me/submissions/ce75a2a4-1eff-49c9-94f5-dd76e99f7293

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
open Formalism.MainNotions.TruncatedSeriesCountingIdentities (Decl CoefExt locC)
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (k m t : ℕ) (sgn : ℤ) (Cl Lo : Finset ℤ) (μ μW : ℤ → ℤ) (μc : ℕ → ℤ → ℤ)
    (hS : ShapeJumps k m t sgn Cl Lo μ)
    (hadd : ∀ a, μ a = μW a + ∑ c ∈ Finset.Icc 1 t, μc c a)
    (hc : ∀ c ∈ Finset.Icc 1 t, ∀ a, μc c a = if a = (c : ℤ) - 1 then 1 else 0) (a : ℤ) :
    μW a = if a ∈ Cl ∪ Lo then 1 else 0 := by
  unfold ShapeJumps at hS
  obtain ⟨-, -, -, -, hdC, hdL, -, -, hμ⟩ := hS
  have hsum : ∑ c ∈ Finset.Icc 1 t, μc c a =
      if a ∈ Finset.Ico (0 : ℤ) (t : ℤ) then 1 else 0 := by
    rw [Finset.sum_congr rfl (fun c hc' => hc c hc' a)]
    by_cases ha : a ∈ Finset.Ico (0 : ℤ) (t : ℤ)
    · rw [if_pos ha]
      rw [Finset.mem_Ico] at ha
      have e : (((a + 1).toNat : ℕ) : ℤ) = a + 1 := Int.toNat_of_nonneg (by omega)
      have hmem : (a + 1).toNat ∈ Finset.Icc 1 t := by
        rw [Finset.mem_Icc]
        omega
      have hzero : ∀ c ∈ Finset.Icc 1 t, c ≠ (a + 1).toNat →
          (if a = (c : ℤ) - 1 then (1 : ℤ) else 0) = 0 := by
        intro c _ hne
        have hx : ¬ (a = (c : ℤ) - 1) := by omega
        rw [if_neg hx]
      rw [Finset.sum_eq_single_of_mem (a + 1).toNat hmem hzero]
      have hx : a = (((a + 1).toNat : ℕ) : ℤ) - 1 := by omega
      rw [if_pos hx]
    · rw [if_neg ha]
      rw [Finset.mem_Ico] at ha
      apply Finset.sum_eq_zero
      intro c hc'
      rw [Finset.mem_Icc] at hc'
      have hx : ¬ (a = (c : ℤ) - 1) := by omega
      rw [if_neg hx]
  have h1 := hadd a
  have h2 := hμ a
  rw [hsum] at h1
  by_cases hCL : a ∈ Cl ∪ Lo
  · have hI : a ∉ Finset.Ico (0 : ℤ) (t : ℤ) := by
      rcases Finset.mem_union.mp hCL with h | h
      · exact Finset.disjoint_left.mp hdC h
      · exact Finset.disjoint_left.mp hdL h
    rw [if_pos hCL]
    rw [if_neg hI] at h1
    rw [if_pos (Finset.mem_union_left _ hCL)] at h2
    omega
  · rw [if_neg hCL]
    by_cases hI : a ∈ Finset.Ico (0 : ℤ) (t : ℤ)
    · rw [if_pos hI] at h1
      rw [if_pos (Finset.mem_union_right _ hI)] at h2
      omega
    · have hn : a ∉ Cl ∪ Lo ∪ Finset.Ico (0 : ℤ) (t : ℤ) :=
        fun h => (Finset.mem_union.mp h).elim hCL hI
      rw [if_neg hI] at h1
      rw [if_neg hn] at h2
      omega
end Formalism.MainNotions.EmbeddingTypes
