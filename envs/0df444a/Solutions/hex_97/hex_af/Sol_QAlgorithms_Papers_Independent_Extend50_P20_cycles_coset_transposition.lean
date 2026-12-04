-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P20.cycles_coset_transposition
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:42:03.415749+00:00
-- url     : https://prove2.me/submissions/ddfc1bd0-e4ac-489d-8f1b-c458de0ece72

import Mathlib
import Definitions.hex_69.hex_91.Def_QAlgorithms_Papers_Independent_Extend50_P20

open Equiv Equiv.Perm

namespace PBTLemma24

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem swap_mul_fixed (σ : Perm α) {a b : α} (hb : σ b = b) (hab : a ≠ b) (ha : σ a = a) :
    (swap a b * σ).cycleType.card = σ.cycleType.card + 1 ∧
      (swap a b * σ).support.card = σ.support.card + 2 := by
  have hd : Disjoint (swap a b) σ := by
    intro x
    by_cases h : x = a
    · subst h; exact Or.inr ha
    by_cases h' : x = b
    · subst h'; exact Or.inr hb
    · exact Or.inl (swap_apply_of_ne_of_ne h h')
  refine ⟨?_, ?_⟩
  · rw [hd.cycleType_mul, (isCycle_swap hab).cycleType, card_support_swap hab]
    simp [add_comm]
  · rw [hd.card_support_mul, card_support_swap hab, add_comm]

theorem swap_mul_moved (σ : Perm α) {a b : α} (hb : σ b = b) (hab : a ≠ b) (ha : σ a ≠ a) :
    (swap a b * σ).cycleType.card = σ.cycleType.card ∧
      (swap a b * σ).support.card = σ.support.card + 1 := by
  set C := σ.cycleOf a with hC
  have haS : a ∈ σ.support := mem_support.mpr ha
  have hCmem : C ∈ σ.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr haS
  set D := σ * C⁻¹ with hD
  have hDC : Disjoint D C := disjoint_mul_inv_of_mem_cycleFactorsFinset hCmem
  have hσ : σ = D * C := by simp [hD]
  clear_value D
  -- the extended cycle
  set l := toList σ a with hl
  have hbl : b ∉ l := by
    rw [hl, mem_toList_iff]
    rintro ⟨hs, -⟩
    have : σ.SameCycle b a := hs.symm
    have hfix : ∀ k : ℤ, (σ ^ k) b = b := fun k => by
      simpa using (zpow_apply_eq_self_of_apply_eq_self hb k)
    obtain ⟨k, hk⟩ := this
    exact hab (by rw [← hk, hfix])
  have hlen : 2 ≤ l.length := two_le_length_toList_iff_mem_support.mpr haS
  obtain ⟨y, l', hyl⟩ : ∃ y l', l = y :: l' := by
    cases h : l with
    | nil => simp [h] at hlen
    | cons y l' => exact ⟨y, l', rfl⟩
  have hy : y = a := by
    have h0 : l[0]'(by omega) = a := by simp [hl, toList]
    simpa [hyl] using h0
  subst hy
  have hg : swap y b * C = List.formPerm (b :: l) := by
    rw [hyl, List.formPerm_cons_cons, ← hyl, hl, formPerm_toList, swap_comm]
  have hnd : (b :: l).Nodup := List.nodup_cons.mpr ⟨hbl, nodup_toList σ y⟩
  have hgc : IsCycle (swap y b * C) := by
    rw [hg]; exact List.isCycle_formPerm hnd (by simp; omega)
  have hgs : (swap y b * C).support.card = C.support.card + 1 := by
    rw [hg, List.support_formPerm_of_nodup _ hnd (by intro x h; simp [hyl] at h),
      List.toFinset_card_of_nodup hnd]
    simp [hl, hC]
  have hCa : C y ≠ y := by rw [hC, cycleOf_apply_self]; exact ha
  have hDa : D y = y := (hDC y).resolve_right hCa
  have hDb : D b = b := by
    rcases hDC b with h | h
    · exact h
    · have : σ b = D (C b) := by rw [hσ]; rfl
      rw [h] at this; rw [← this, hb]
  have hDs : Disjoint D (swap y b) := by
    intro x
    by_cases h : x = y
    · subst h; exact Or.inl hDa
    by_cases h' : x = b
    · subst h'; exact Or.inl hDb
    · exact Or.inr (swap_apply_of_ne_of_ne h h')
  have hDg : Disjoint D (swap y b * C) := hDs.mul_right hDC
  have heq : swap y b * σ = D * (swap y b * C) := by
    rw [hσ, ← mul_assoc, ← hDs.commute.eq, mul_assoc]
  have hCc : IsCycle C := isCycle_cycleOf σ ha
  rw [heq, hσ, hDg.cycleType_mul, hDC.cycleType_mul, hgc.cycleType, hCc.cycleType,
    hDg.card_support_mul, hDC.card_support_mul, hgs]
  simp [add_assoc]

/-- Number of cycles, fixed points included. -/
def cyc (σ : Perm α) : ℕ := σ.cycleType.card + (Fintype.card α - σ.support.card)

theorem cyc_swap_mul (σ : Perm α) {a b : α} (hb : σ b = b) (hab : a ≠ b) :
    cyc (swap a b * σ) + 1 = cyc σ := by
  have hle : (swap a b * σ).support.card ≤ Fintype.card α := Finset.card_le_univ _
  unfold cyc
  by_cases ha : σ a = a
  · obtain ⟨h1, h2⟩ := swap_mul_fixed σ hb hab ha
    omega
  · obtain ⟨h1, h2⟩ := swap_mul_moved σ hb hab ha
    omega

/-- The last letter fixed: `Fin.castSucc` onto its range. -/
def castSuccEquiv (r : ℕ) := (Fin.castSuccEmb (n := r)).toEquivRange

theorem ext_last {r : ℕ} (pi : Perm (Fin r)) :
    Equiv.permCongr finSumFinEquiv (Equiv.sumCongr pi (Equiv.refl (Fin 1))) (Fin.last r) =
      Fin.last r := by
  rw [Equiv.permCongr_apply, finSumFinEquiv_symm_last]
  exact Fin.ext (by simp)

theorem ext_castSucc {r : ℕ} (pi : Perm (Fin r)) (i : Fin r) :
    Equiv.permCongr finSumFinEquiv (Equiv.sumCongr pi (Equiv.refl (Fin 1))) (Fin.castSucc i) =
      Fin.castSucc (pi i) := by
  have h : Fin.castSucc i = Fin.castAdd 1 i := Fin.eq_of_val_eq rfl
  rw [Equiv.permCongr_apply, h, finSumFinEquiv_symm_apply_castAdd]
  exact Fin.ext (by simp)

theorem extend_eq {r : ℕ} (pi : Perm (Fin r)) :
    Equiv.permCongr finSumFinEquiv (Equiv.sumCongr pi (Equiv.refl (Fin 1))) =
      pi.extendDomain (castSuccEquiv r) := by
  refine Equiv.ext fun x => ?_
  induction x using Fin.lastCases with
  | last =>
    rw [extendDomain_apply_not_subtype, ext_last]
    rintro ⟨y, hy⟩
    exact Fin.castSucc_ne_last y hy
  | cast i =>
    have : Fin.castSucc i = ((castSuccEquiv r) i : Fin (r+1)) := rfl
    rw [ext_castSucc, this, extendDomain_apply_image]
    rfl

theorem cyc_extend {r : ℕ} (pi : Perm (Fin r)) :
    cyc (Equiv.permCongr finSumFinEquiv (Equiv.sumCongr pi (Equiv.refl (Fin 1)))) = cyc pi + 1 := by
  have hle : pi.support.card ≤ Fintype.card (Fin r) := Finset.card_le_univ _
  rw [extend_eq]
  unfold cyc
  rw [cycleType_extendDomain, card_support_extend_domain]
  simp only [Fintype.card_fin] at hle ⊢
  omega

theorem lemma24_cyc (r : ℕ) (pi : Perm (Fin r)) (a : Fin (r+1)) :
    cyc (swap a (Fin.last r) *
        Equiv.permCongr finSumFinEquiv (Equiv.sumCongr pi (Equiv.refl (Fin 1)))) =
      cyc pi + (if a = Fin.last r then 1 else 0) := by
  split_ifs with h
  · subst h; rw [swap_self, ← Equiv.Perm.one_def, one_mul, cyc_extend]
  · have := cyc_swap_mul _ (ext_last pi) h
    rw [cyc_extend] at this
    omega

end PBTLemma24

theorem solution (r : ℕ) (pi : Equiv.Perm (Fin r)) (a : Fin (r+1)) :
    QAlgorithms.Papers.Independent.Extend50.P20.cycleCount
        (Equiv.swap a (Fin.last r) * QAlgorithms.Papers.Independent.Extend50.P20.fixLast pi) =
      QAlgorithms.Papers.Independent.Extend50.P20.cycleCount pi +
        (if a = Fin.last r then 1 else 0) := by
  classical
  have hfix : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)),
      (Finset.univ.filter fun x => σ x = x).card = n - σ.support.card := by
    intro n σ
    have h : (Finset.univ.filter fun x => σ x = x) = σ.supportᶜ := by ext x; simp
    rw [h, Finset.card_compl, Fintype.card_fin]
  have := PBTLemma24.lemma24_cyc r pi a
  simp only [PBTLemma24.cyc, Fintype.card_fin] at this
  unfold QAlgorithms.Papers.Independent.Extend50.P20.cycleCount
    QAlgorithms.Papers.Independent.Extend50.P20.fixLast
  rw [hfix, hfix]
  convert this
