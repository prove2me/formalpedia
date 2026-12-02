-- Prove2me | solution 1 for SeqPostedPricing.MatroidSPM.blocked_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:04:02.260438+00:00
-- url     : https://prove2.me/submissions/abf4a2a7-e8f6-4bda-ad56-6fb8b9dae052

import Mathlib
import Definitions.hex_12.hex_ad.Def_SeqPostedPricing_MatroidSPM_IsMatroid
import Definitions.hex_7e.hex_6d.Def_SeqPostedPricing_MatroidSPM_span
import Definitions.hex_82.hex_b3.Def_SeqPostedPricing_MatroidSPM_spmOffered
import Definitions.hex_da.hex_16.Def_SeqPostedPricing_MatroidSPM_IsDecreasingOrder
set_option maxHeartbeats 800000
open SeqPostedPricing.MatroidSPM

namespace Round5BlockedSupport
lemma spm_zero {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v : Fin n → ℝ) : spmServedBefore Feas p active σ v 0 = ∅ := by
  simp [spmServedBefore]

lemma spm_succ {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (σ : Fin n ≃ Fin n) (v : Fin n → ℝ) (m : ℕ) (hm : m < n) :
    spmServedBefore Feas p active σ v (m + 1)
      = spmStep Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm⟩) := by
  unfold spmServedBefore
  rw [List.take_add_one, List.foldl_append]
  simp [hm]

lemma step_cases {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
    (v : Fin n → ℝ) (A : Finset (Fin n)) (x : Fin n) :
    (x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x ∧ spmStep Feas p active v A x = insert x A) ∨
    (¬ (x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x) ∧ spmStep Feas p active v A x = A) := by
  unfold spmStep
  by_cases h : x ∈ active ∧ Feas (insert x A) ∧ p x ≤ v x
  · left; exact ⟨h.1, h.2.1, h.2.2, if_pos h⟩
  · right; exact ⟨h, if_neg h⟩



section
variable {n : ℕ} (Feas : Finset (Fin n) → Prop) (p : Fin n → ℝ) (active : Finset (Fin n))
  (σ : Fin n ≃ Fin n)

lemma spm_basic (hF0 : Feas ∅) (v : Fin n → ℝ) : ∀ m : ℕ, m ≤ n →
    (∀ j ∈ spmServedBefore Feas p active σ v m, j ∈ active ∧ (σ.symm j).val < m)
    ∧ Feas (spmServedBefore Feas p active σ v m) := by
  intro m
  induction m with
  | zero => intro _; rw [spm_zero]; exact ⟨by simp, hF0⟩
  | succ m ih =>
    intro hm
    have hm' : m < n := hm
    obtain ⟨h1, h2⟩ := ih hm'.le
    rw [spm_succ _ _ _ _ _ m hm']
    rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
      with ⟨ha, hf, _, he⟩ | ⟨_, he⟩
    · rw [he]
      refine ⟨fun j hj => ?_, hf⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨ha, by simp⟩
      · exact ⟨(h1 j hj).1, by have := (h1 j hj).2; omega⟩
    · rw [he]
      exact ⟨fun j hj => ⟨(h1 j hj).1, by have := (h1 j hj).2; omega⟩, h2⟩

lemma spm_mem (v : Fin n → ℝ) (j : Fin n) : ∀ m : ℕ, m ≤ n →
    (j ∈ spmServedBefore Feas p active σ v m ↔
      ((σ.symm j).val < m ∧ j ∈ active ∧
        Feas (insert j (spmServedBefore Feas p active σ v (σ.symm j).val)) ∧ p j ≤ v j)) := by
  intro m
  induction m with
  | zero => intro _; simp [spm_zero]
  | succ m ih =>
    intro hm
    have hm' : m < n := hm
    have ih := ih hm'.le
    rw [spm_succ _ _ _ _ _ m hm']
    by_cases hjx : j = σ ⟨m, hm'⟩
    · have hidx : (σ.symm j).val = m := by rw [hjx]; simp
      have hjS : j ∉ spmServedBefore Feas p active σ v m := by
        intro h; have := (ih.1 h).1; omega
      rw [hidx]
      rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
        with ⟨ha, hf, hpv, he⟩ | ⟨hno, he⟩
      · rw [he]
        constructor
        · intro _
          rw [hjx]
          exact ⟨by omega, ha, hf, hpv⟩
        · intro _
          rw [hjx]; exact Finset.mem_insert_self _ _
      · rw [he]
        constructor
        · intro h; exact absurd h hjS
        · rintro ⟨_, ha, hf, hpv⟩
          rw [hjx] at ha hf hpv
          exact absurd ⟨ha, hf, hpv⟩ hno
    · have hidx : (σ.symm j).val ≠ m := by
        intro h
        apply hjx
        have : σ.symm j = ⟨m, hm'⟩ := Fin.ext h
        rw [← this, Equiv.apply_symm_apply]
      have hmem : j ∈ spmStep Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
          ↔ j ∈ spmServedBefore Feas p active σ v m := by
        rcases step_cases Feas p active v (spmServedBefore Feas p active σ v m) (σ ⟨m, hm'⟩)
          with ⟨_, _, _, he⟩ | ⟨_, he⟩
        · rw [he, Finset.mem_insert]
          constructor
          · rintro (h | h)
            · exact absurd h hjx
            · exact h
          · exact fun h => Or.inr h
        · rw [he]
      rw [hmem, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩


end

lemma rank_maximal {n : ℕ} (Feas : Finset (Fin n) → Prop) (hmat : IsMatroid Feas)
    (S B : Finset (Fin n)) (hBS : B ⊆ S) (hB : Feas B)
    (hmax : ∀ e ∈ S, e ∉ B → ¬ Feas (insert e B)) :
    B.card = rank Feas S := by
  classical
  apply Nat.le_antisymm
  · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBS, hB⟩)
  · apply Finset.sup_le
    intro A hA
    obtain ⟨hAS, hA⟩ := Finset.mem_filter.mp hA
    have hAS := Finset.mem_powerset.mp hAS
    by_contra h
    obtain ⟨e, he, hnew⟩ := hmat.2 A B hA hB (Nat.lt_of_not_ge h)
    obtain ⟨heA, heB⟩ := Finset.mem_sdiff.mp he
    exact hmax e (hAS heA) heB hnew


lemma rank_indep {n : ℕ} (Feas : Finset (Fin n) → Prop) (A : Finset (Fin n))
    (hA : Feas A) : rank Feas A = A.card := by
  classical
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro B hB
    exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)
  · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl A), hA⟩)

lemma mem_span_iff_of_indep {n : ℕ} (Feas : Finset (Fin n) → Prop) (hmat : IsMatroid Feas)
    (A : Finset (Fin n)) (hA : Feas A) (e : Fin n) :
    e ∈ span Feas A ↔ e ∈ A ∨ ¬ Feas (insert e A) := by
  classical
  constructor
  · intro he
    by_cases hea : e ∈ A
    · exact Or.inl hea
    · right
      intro hi
      have hr := (Finset.mem_filter.mp he).2
      rw [rank_indep Feas (insert e A) hi, rank_indep Feas A hA,
        Finset.card_insert_of_notMem hea] at hr
      omega
  · rintro (hea | hi)
    · simp [span, Finset.insert_eq_of_mem hea]
    · have hr : A.card = rank Feas (insert e A) := by
        apply rank_maximal Feas hmat (insert e A) A (Finset.subset_insert e A) hA
        intro j hj hjA
        have heq : j = e := (Finset.mem_insert.mp hj).resolve_right hjA
        simpa only [heq] using hi
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hr.symm.trans (rank_indep Feas A hA).symm⟩

lemma span_mono_of_indep {n : ℕ} (Feas : Finset (Fin n) → Prop) (hmat : IsMatroid Feas)
    (A B : Finset (Fin n)) (hA : Feas A) (hB : Feas B) (hAB : A ⊆ B) :
    span Feas A ⊆ span Feas B := by
  intro e he
  apply (mem_span_iff_of_indep Feas hmat B hB e).mpr
  rcases (mem_span_iff_of_indep Feas hmat A hA e).mp he with hea | hi
  · exact Or.inl (hAB hea)
  · right
    exact fun hIB => hi (hmat.1 (insert e B) (insert e A) hIB (Finset.insert_subset_insert e hAB))

end Round5BlockedSupport
open Round5BlockedSupport

theorem solution {n : ℕ} (Feas : Finset (Fin n) → Prop) (hmat : IsMatroid Feas)
    (p : Fin n → ℝ) (active : Finset (Fin n)) (σ : Fin n ≃ Fin n)
    (hσ : IsDecreasingOrder p active σ) (v : Fin n → ℝ) (t : Fin n)
    (ht : σ t ∈ active) (hblk : ¬ spmOffered Feas p active σ v t)
    (hloop : σ t ∉ span Feas ∅) :
    ∃ s : Fin n, s < t ∧
      σ s ∈ spmServedBefore Feas p active σ v ((s : ℕ) + 1) ∧
      σ s ∉ spmServedBefore Feas p active σ v (s : ℕ) ∧
      σ t ∈ span Feas (spmServedBefore Feas p active σ v ((s : ℕ) + 1)) ∧
      σ t ∉ span Feas (spmServedBefore Feas p active σ v (s : ℕ)) ∧
      p (σ t) ≤ p (σ s) ∧
      ∀ s' : Fin n,
        σ t ∈ span Feas (spmServedBefore Feas p active σ v ((s' : ℕ) + 1)) →
        σ t ∉ span Feas (spmServedBefore Feas p active σ v (s' : ℕ)) → s' = s := by
  classical
  have hF0 : Feas ∅ := by
    by_contra hn
    have hnone : ∀ B : Finset (Fin n), ¬ Feas B :=
      fun B hB => hn (hmat.1 B ∅ hB (Finset.empty_subset B))
    have hr0 : ∀ B : Finset (Fin n), rank Feas B = 0 := by
      intro B
      simp [rank, Finset.filter_eq_empty_iff.mpr (fun C _ => hnone C)]
    exact hloop (by simp [span, hr0])
  let A : ℕ → Finset (Fin n) := spmServedBefore Feas p active σ v
  have hAf : ∀ m, m ≤ n → Feas (A m) :=
    fun m hm => (spm_basic Feas p active σ hF0 v m hm).2
  have hAm : ∀ a b, a ≤ b → b ≤ n → A a ⊆ A b := by
    intro a b hab hbn e he
    have he' := (spm_mem Feas p active σ v e a (hab.trans hbn)).mp he
    exact (spm_mem Feas p active σ v e b hbn).mpr ⟨lt_of_lt_of_le he'.1 hab, he'.2⟩
  let P : ℕ → Prop := fun m => σ t ∈ span Feas (A m)
  have hP0 : ¬ P 0 := by simpa [P, A, spm_zero] using hloop
  have hPt : P t.val := by
    apply (mem_span_iff_of_indep Feas hmat (A t.val) (hAf _ t.isLt.le) (σ t)).mpr
    right
    exact fun hf => hblk ⟨ht, hf⟩
  have hPm : ∀ a b, a ≤ b → b ≤ n → P a → P b := by
    intro a b hab hbn he
    exact span_mono_of_indep Feas hmat (A a) (A b)
      (hAf _ (hab.trans hbn)) (hAf _ hbn) (hAm a b hab hbn) he
  have hex : ∃ k : ℕ, P k := ⟨t.val, hPt⟩
  let k : ℕ := Nat.find hex
  have hkP : P k := Nat.find_spec hex
  have hkt : k ≤ t.val := Nat.find_min' hex hPt
  have hkpos : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    exact hP0 (hk0 ▸ hkP)
  have hprev : ¬ P (k - 1) := Nat.find_min hex (by omega)
  let s : Fin n := ⟨k - 1, by omega⟩
  have hslt : s < t := by change k - 1 < t.val; omega
  have hsP : P (s.val + 1) := by
    have heq : s.val + 1 = k := by dsimp [s]; omega
    rw [heq]
    exact hkP
  have hsnot : ¬ P s.val := hprev
  have hchange : A (s.val + 1) ≠ A s.val := by
    intro heq
    apply hsnot
    change σ t ∈ span Feas (A s.val)
    rw [← heq]
    exact hsP
  have hstep : A (s.val + 1) = spmStep Feas p active v (A s.val) (σ s) :=
    spm_succ Feas p active σ v s.val s.isLt
  have hserved : σ s ∈ A (s.val + 1) ∧ σ s ∈ active := by
    rcases step_cases Feas p active v (A s.val) (σ s) with ⟨ha, _, _, he⟩ | ⟨_, he⟩
    · rw [hstep, he]
      exact ⟨Finset.mem_insert_self _ _, ha⟩
    · exact False.elim (hchange (hstep.trans he))
  have hnew : σ s ∉ A s.val := by
    intro he
    have hh := ((spm_basic Feas p active σ hF0 v s.val s.isLt.le).1 (σ s) he).2
    simpa using hh
  refine ⟨s, hslt, hserved.1, hnew, hsP, hsnot,
    hσ s t hslt.le hserved.2 ht, ?_⟩
  intro s' hs'P hs'not
  apply Fin.ext
  apply Nat.le_antisymm
  · by_contra hn
    have hss' : s.val + 1 ≤ s'.val := by omega
    exact hs'not (hPm _ _ hss' s'.isLt.le hsP)
  · by_contra hn
    have hs's : s'.val + 1 ≤ s.val := by omega
    exact hsnot (hPm _ _ hs's s.isLt.le hs'P)

#print axioms solution
