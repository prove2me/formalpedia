-- Prove2me | solution 1 for FairTeamContracts.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:13.056577+00:00
-- url     : https://prove2.me/submissions/06e0c794-0880-4c41-b276-fd78f8caf181

import Mathlib
import Definitions.hex_a0.hex_62.Def_SubsamplingSM_Offline_IsSubmodular
import Definitions.hex_62.hex_49.Def_FairTeamContracts_IsSuccessFn
import Definitions.hex_30.hex_1f.Def_FairTeamContracts_IsFair
import Definitions.hex_3e.hex_48.Def_FairTeamContracts_marg

open FairTeamContracts

-- Except for j, every team member still wants to work against any subset
-- of the other team members after the swap.
private theorem swap_incentive {n : ℕ} {f : Finset (Fin n) → ℝ} {c : Fin n → ℝ}
    {S : Finset (Fin n)} {α : Fin n → ℝ}
    (hf : IsSuccessFn f) (hsub : SubsamplingSM.Offline.IsSubmodular f)
    (hα : IsTeamContract S α) (hfeas : IsFeasible f c S α)
    {i j k : Fin n} (hij : α i ≤ α j) (hk : k ∈ S) (hkj : k ≠ j)
    {T : Finset (Fin n)} (hT : T ⊆ S) (hkT : k ∉ T) :
    (α ∘ Equiv.swap i j) k * f (insert k T) - c k ≥ (α ∘ Equiv.swap i j) k * f T := by
  have hshare : α k ≤ (α ∘ Equiv.swap i j) k := by
    by_cases hki : k = i
    · simpa only [hki, Function.comp_apply, Equiv.swap_apply_left] using hij
    · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, le_refl]
  have hdim := hsub T (S.erase k) k (Finset.subset_erase.mpr ⟨hT, hkT⟩)
    (Finset.notMem_erase k S)
  rw [Finset.insert_erase hk] at hdim
  have hbound : c k ≤ (α ∘ Equiv.swap i j) k * (f (insert k T) - f T) := calc
    c k ≤ α k * (f S - f (S.erase k)) := by
      rw [mul_sub]
      linarith only [hfeas k hk]
    _ ≤ α k * (f (insert k T) - f T) :=
      mul_le_mul_of_nonneg_left hdim (hα k hk).1
    _ ≤ _ := mul_le_mul_of_nonneg_right hshare
      (sub_nonneg.mpr (hf.1 _ _ (Finset.subset_insert k T)))
  rw [mul_sub] at hbound
  linarith only [hbound]

private theorem below_cutoff_iff {n : ℕ} {f : Finset (Fin n) → ℝ} {c : Fin n → ℝ}
    {S : Finset (Fin n)} {α : Fin n → ℝ}
    (hf : IsSuccessFn f) (hc : ∀ i, 0 ≤ c i)
    (hα : IsTeamContract S α) (hfeas : IsFeasible f c S α)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) :
    α i < cutoff f c S j ↔ α i * f S - c j < α i * f (S.erase j) := by
  unfold cutoff marg
  rcases (hf.1 _ _ (Finset.erase_subset j S)).eq_or_lt with heq | hlt
  · have h := hfeas j hj
    rw [heq] at h ⊢
    have hzero : c j = 0 := by linarith only [h, hc j]
    simp [hzero, not_lt_of_ge (hα i hi).1]
  · rw [lt_div_iff₀ (sub_pos.mpr hlt), mul_sub]
    exact sub_lt_comm

theorem solution {n : ℕ} (f : Finset (Fin n) → ℝ) (c : Fin n → ℝ)
    (hf : IsSuccessFn f) (hsub : SubsamplingSM.Offline.IsSubmodular f) (hc : ∀ i, 0 ≤ c i)
    (S : Finset (Fin n)) (α : Fin n → ℝ) (hα : IsTeamContract S α) (hfeas : IsFeasible f c S α)
    (hfS : 0 < f S) :
    IsFair f c S α ↔ ∀ i ∈ S, ∀ j ∈ S, α i < α j →
      α i < cutoff f c S j ∧ α j * (f (S.erase j) / f S) ≤ α i := by
  constructor
  · intro hfair i hi j hj hij
    obtain ⟨E, hE, hpay, _⟩ := hfair.2.2 i hi j hj
    have hij' : i ≠ j := fun h => (ne_of_lt hij) (congrArg α h)
    have hkeep : S.erase j ⊆ E := by
      intro k hk
      obtain ⟨hkj, hkS⟩ := Finset.mem_erase.mp hk
      by_contra hkE
      exact (not_lt_of_ge (swap_incentive hf hsub hα hfeas hij.le hkS hkj hE.1 hkE))
        (hE.2.2 k (Finset.mem_sdiff.mpr ⟨hkS, hkE⟩))
    have hiE := hkeep (Finset.mem_erase.mpr ⟨hij', hi⟩)
    rw [if_pos hiE] at hpay
    have hreward : α j * f E ≤ α i * f S := by linarith only [hpay]
    have hjE : j ∉ E := by
      intro hjE
      have heq : E = S :=
        Finset.Subset.antisymm hE.1 ((Finset.erase_subset_iff_of_mem hjE).mp hkeep)
      rw [heq] at hreward
      exact (not_le_of_gt (mul_lt_mul_of_pos_right hij hfS)) hreward
    have heq : E = S.erase j :=
      Finset.Subset.antisymm (Finset.subset_erase.mpr ⟨hE.1, hjE⟩) hkeep
    have hout := hE.2.2 j (Finset.mem_sdiff.mpr ⟨hj, hjE⟩)
    rw [heq] at hout hreward
    refine ⟨(below_cutoff_iff hf hc hα hfeas hi hj).mpr ?_, ?_⟩
    · simpa only [Function.comp_apply, Equiv.swap_apply_right, Finset.insert_erase hj] using hout
    · rwa [← mul_div_assoc, div_le_iff₀ hfS]
  · intro hpairs
    refine ⟨hα, hfeas, ?_⟩
    have ordered : ∀ i ∈ S, ∀ j ∈ S, α i ≤ α j →
        ∃ E : Finset (Fin n), IsPNE f c S (α ∘ Equiv.swap i j) E ∧
          α i * f S - c i ≥ α j * f E - (if i ∈ E then c i else 0) ∧
          α j * f S - c j ≥ α i * f E - (if j ∈ E then c j else 0) := by
      intro i hi j hj hij
      rcases hij.eq_or_lt with heq | hlt
      · have hswap : α ∘ Equiv.swap i j = α := by
          funext k
          by_cases hki : k = i
          · simp [hki, heq]
          by_cases hkj : k = j
          · simp [hkj, heq]
          simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
        refine ⟨S, ?_, ?_, ?_⟩
        · rw [hswap]
          exact ⟨Finset.Subset.refl _, hfeas, by simp⟩
        · simp [hi, heq]
        · simp [hj, heq]
      · obtain ⟨hcut, hratio⟩ := hpairs i hi j hj hlt
        have hij' : i ≠ j := fun h => (ne_of_lt hlt) (congrArg α h)
        refine ⟨S.erase j, ⟨Finset.erase_subset j S, ?_, ?_⟩, ?_, ?_⟩
        · intro k hk
          have hT := (Finset.erase_subset k (S.erase j)).trans (Finset.erase_subset j S)
          simpa only [Finset.insert_erase hk] using
            swap_incentive hf hsub hα hfeas hlt.le (Finset.mem_of_mem_erase hk)
              (Finset.ne_of_mem_erase hk) hT (Finset.notMem_erase k _)
        · intro k hk
          obtain ⟨hkS, hkn⟩ := Finset.mem_sdiff.mp hk
          have hkj : k = j := by
            by_contra hne
            exact hkn (Finset.mem_erase.mpr ⟨hne, hkS⟩)
          subst k
          simpa only [Function.comp_apply, Equiv.swap_apply_right, Finset.insert_erase hj] using
            (below_cutoff_iff hf hc hα hfeas hi hj).mp hcut
        · rw [if_pos (Finset.mem_erase.mpr ⟨hij', hi⟩)]
          rw [← mul_div_assoc, div_le_iff₀ hfS] at hratio
          exact sub_le_sub hratio le_rfl
        · rw [if_neg (Finset.notMem_erase j S), sub_zero]
          exact (mul_le_mul_of_nonneg_right hlt.le (hf.2.2 _).1).trans (hfeas j hj)
    intro i hi j hj
    rcases le_total (α i) (α j) with hij | hji
    · exact ordered i hi j hj hij
    · obtain ⟨E, hE, hpayj, hpayi⟩ := ordered j hj i hi hji
      rw [Equiv.swap_comm] at hE
      exact ⟨E, hE, hpayi, hpayj⟩
