-- Prove2me | solution 1 for EFXMultigraph.lemma_A_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:07:54.859567+00:00
-- url     : https://prove2.me/submissions/db75046c-4ba1-45b4-a380-d59f7b48c644

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model

set_option autoImplicit false


namespace EFXMultigraph
namespace PkgA

section Cancel
variable {G : Type*} [DecidableEq G]

theorem canc_union {v : Finset G → ℝ} (hc : IsCancelable v) {S T : Finset G} (hST : v S ≤ v T) :
    ∀ U : Finset G, Disjoint U (S ∪ T) → v (S ∪ U) ≤ v (T ∪ U) := by
  intro U
  refine Finset.induction_on U ?_ ?_
  · intro _; simpa using hST
  · intro a U ha ih hU
    have hU' : Disjoint U (S ∪ T) := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hU
    have h1 := ih hU'
    have haST : a ∉ S ∪ T := fun h => Finset.disjoint_left.mp hU (Finset.mem_insert_self _ _) h
    have hnot : a ∉ (S ∪ U) ∪ (T ∪ U) := by
      simp only [Finset.mem_union, not_or] at haST ⊢
      exact ⟨⟨haST.1, ha⟩, haST.2, ha⟩
    rw [Finset.union_insert, Finset.union_insert]
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    exact absurd (hc (S ∪ U) (T ∪ U) a hnot hlt) (not_lt.mpr h1)

theorem canc_strict {v : Finset G → ℝ} (hc : IsCancelable v) {S T U : Finset G}
    (hU : Disjoint U (S ∪ T)) (h : v (S ∪ U) < v (T ∪ U)) : v S < v T := by
  by_contra h'
  have h' := le_of_not_gt h'
  have := canc_union hc h' U (by rw [Finset.union_comm]; exact hU)
  linarith

theorem exch {v : Finset G → ℝ} (hc : IsCancelable v) {a b : G} {U : Finset G}
    (hab : v {a} ≤ v {b}) (ha : a ∉ U) (hb : b ∉ U) : v (insert a U) ≤ v (insert b U) := by
  have hd : Disjoint U ({a} ∪ {b}) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact ha hx
    · exact hb hx
  have := canc_union hc hab U hd
  rw [Finset.insert_eq a U, Finset.insert_eq b U]
  exact this

/-- removing the larger of two goods gives no more value -/
theorem exch_erase {v : Finset G → ℝ} (hc : IsCancelable v) {a b : G} {A : Finset G}
    (hab : v {a} ≤ v {b}) (ha : a ∈ A) (hb : b ∈ A) : v (A.erase b) ≤ v (A.erase a) := by
  by_cases h : a = b
  · subst h; exact le_rfl
  have e1 : A.erase b = insert a ((A.erase a).erase b) := by
    rw [Finset.erase_right_comm, Finset.insert_erase]
    exact Finset.mem_erase.mpr ⟨h, ha⟩
  have e2 : A.erase a = insert b ((A.erase a).erase b) := by
    rw [Finset.insert_erase]
    exact Finset.mem_erase.mpr ⟨Ne.symm h, hb⟩
  calc v (A.erase b) = v (insert a ((A.erase a).erase b)) := congrArg v e1
    _ ≤ v (insert b ((A.erase a).erase b)) := exch hc hab (by simp) (by simp)
    _ = v (A.erase a) := congrArg v e2.symm

/-- no two partitions of the same set with both parts strictly better -/
theorem no_strict_dom {v : Finset G → ℝ} (hc : IsCancelable v) {A₁ A₂ B₁ B₂ : Finset G}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (hsame : A₁ ∪ A₂ = B₁ ∪ B₂) :
    ¬ (v B₁ < v A₁ ∧ v B₂ < v A₂) := by
  rintro ⟨h1, h2⟩
  have memA : ∀ x, x ∈ B₁ ∪ B₂ → x ∈ A₁ ∨ x ∈ A₂ := by
    intro x hx; rw [← hsame] at hx; exact Finset.mem_union.mp hx
  have memB : ∀ x, x ∈ A₁ ∪ A₂ → x ∈ B₁ ∨ x ∈ B₂ := by
    intro x hx; rw [hsame] at hx; exact Finset.mem_union.mp hx
  set a := A₁ ∩ B₁
  set b := A₁ ∩ B₂
  set c := A₂ ∩ B₁
  set d := A₂ ∩ B₂
  have eB1 : B₁ = c ∪ a := by
    ext x; simp only [c, a, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memA x (Finset.mem_union_left _ hx) with h | h <;> tauto
    · tauto
  have eA1 : A₁ = b ∪ a := by
    ext x; simp only [b, a, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memB x (Finset.mem_union_left _ hx) with h | h <;> tauto
    · tauto
  have eB2 : B₂ = b ∪ d := by
    ext x; simp only [b, d, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memA x (Finset.mem_union_right _ hx) with h | h <;> tauto
    · tauto
  have eA2 : A₂ = c ∪ d := by
    ext x; simp only [c, d, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memB x (Finset.mem_union_right _ hx) with h | h <;> tauto
    · tauto
  have dA := Finset.disjoint_left.mp hA
  have dB := Finset.disjoint_left.mp hB
  have hcb : v c < v b := by
    rw [eB1, eA1] at h1
    refine canc_strict hc ?_ h1
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [a, b, c, Finset.mem_union, Finset.mem_inter] at hx hx'
    rcases hx' with h | h
    · exact dA hx.1 h.1
    · exact dB hx.2 h.2
  have hbc : v b < v c := by
    rw [eB2, eA2] at h2
    have h2' : v (b ∪ d) < v (c ∪ d) := h2
    refine canc_strict hc ?_ h2'
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [b, c, d, Finset.mem_union, Finset.mem_inter] at hx hx'
    rcases hx' with h | h
    · exact dA h.1 hx.1
    · exact dB h.2 hx.2
  linarith

theorem real_one (a1 a2 b1 b2 : ℝ) (h1 : ¬ (b1 < a1 ∧ b2 < a2)) (h2 : ¬ (b1 < a2 ∧ b2 < a1)) :
    min b1 b2 < min a1 a2 → max a1 a2 ≤ max b1 b2 := by
  intro h
  by_contra hc
  have hc := lt_of_not_ge hc
  rcases min_lt_iff.mp h with hb | hb <;> rw [lt_min_iff] at hb <;>
    rcases max_choice a1 a2 with hm | hm <;> rw [hm] at hc <;> rw [max_lt_iff] at hc
  · exact h2 ⟨hb.2, hc.2⟩
  · exact h1 ⟨hb.1, hc.2⟩
  · exact h1 ⟨hc.1, hb.2⟩
  · exact h2 ⟨hc.1, hb.1⟩

theorem lemmaA4_core {v : Finset G → ℝ} (hc : IsCancelable v) (A₁ A₂ B₁ B₂ : Finset G)
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (hsame : A₁ ∪ A₂ = B₁ ∪ B₂) :
    (min (v B₁) (v B₂) < min (v A₁) (v A₂) → max (v A₁) (v A₂) ≤ max (v B₁) (v B₂)) ∧
    (|v B₁ - v B₂| ≤ |v A₁ - v A₂| →
      min (v A₁) (v A₂) ≤ min (v B₁) (v B₂) ∧ max (v B₁) (v B₂) ≤ max (v A₁) (v A₂)) := by
  have n1 := no_strict_dom hc hA hB hsame
  have n2 := no_strict_dom hc hA.symm hB (by rw [Finset.union_comm]; exact hsame)
  have n3 := no_strict_dom hc hB hA hsame.symm
  have n4 := no_strict_dom hc hB.symm hA (by rw [Finset.union_comm]; exact hsame.symm)
  have r1 := real_one (v A₁) (v A₂) (v B₁) (v B₂) n1 n2
  have r2 := real_one (v B₁) (v B₂) (v A₁) (v A₂) n3 n4
  refine ⟨r1, fun h => ?_⟩
  have h : max (v B₁) (v B₂) - min (v B₁) (v B₂) ≤ max (v A₁) (v A₂) - min (v A₁) (v A₂) := by
    rw [max_sub_min_eq_abs, max_sub_min_eq_abs, abs_sub_comm (v B₂), abs_sub_comm (v A₂)]; exact h
  have m1 : min (v A₁) (v A₂) ≤ min (v B₁) (v B₂) := by
    by_contra hc'
    have hc' := lt_of_not_ge hc'
    have := r1 hc'
    linarith
  refine ⟨m1, ?_⟩
  rcases lt_or_eq_of_le m1 with hl | he
  · exact r2 hl
  · linarith

end Cancel

section A9
variable {G : Type*} [DecidableEq G]

theorem canc_diff {v : Finset G → ℝ} (hc : IsCancelable v) {A B : Finset G} (h : v A < v B) :
    v (A \ B) < v (B \ A) := by
  refine canc_strict hc (U := A ∩ B) ?_ ?_
  · rw [Finset.disjoint_left]; intro z hz hz'
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hz hz'
    tauto
  · rwa [Finset.sdiff_union_inter, Finset.inter_comm, Finset.sdiff_union_inter]

theorem uncanc_diff {v : Finset G → ℝ} (hc : IsCancelable v) {A B : Finset G}
    (h : v (A \ B) ≤ v (B \ A)) : v A ≤ v B := by
  have := canc_union hc h (A ∩ B) (by
    rw [Finset.disjoint_left]; intro z hz hz'
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hz hz'
    tauto)
  rwa [Finset.sdiff_union_inter, Finset.inter_comm, Finset.sdiff_union_inter] at this

theorem A9_CD {v : Finset G → ℝ} (hc : IsCancelable v) {S₁ T₁ : Finset G} {x y : G}
    (hx : x ∈ S₁) (hy : y ∈ T₁) (hxy : v (T₁.erase y) < v (S₁.erase x)) (hyx : v {y} ≤ v {x}) :
    v (T₁ \ S₁) ≤ v (S₁ \ T₁) := by
  have hd := canc_diff hc hxy
  by_cases hxT : x ∈ T₁ <;> by_cases hyS : y ∈ S₁
  · -- x, y ∈ I
    by_cases hxy' : x = y
    · subst hxy'
      have e1 : T₁.erase x \ S₁.erase x = T₁ \ S₁ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
        by_cases hz : z = x
        · subst hz; simp_all
        · simp [hz]
      have e2 : S₁.erase x \ T₁.erase x = S₁ \ T₁ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
        by_cases hz : z = x
        · subst hz; simp_all
        · simp [hz]
      rw [e1, e2] at hd; exact hd.le
    · have e1 : T₁.erase y \ S₁.erase x = insert x (T₁ \ S₁) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        by_cases hz : z = x
        · subst hz; simp_all
        · by_cases hz' : z = y
          · subst hz'; simp_all
          · simp [hz, hz']
      have hne : y ≠ x := fun h => hxy' h.symm
      have e2 : S₁.erase x \ T₁.erase y = insert y (S₁ \ T₁) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        by_cases hz : z = y
        · subst hz; simp_all
        · by_cases hz' : z = x
          · subst hz'; simp_all
          · simp [hz, hz']
      rw [e1, e2] at hd
      have h2 : v (insert y (S₁ \ T₁)) ≤ v (insert x (S₁ \ T₁)) :=
        exch hc hyx (by simp [hy]) (by simp [hxT])
      have h3 := lt_of_lt_of_le hd h2
      have hxn : x ∉ (S₁ \ T₁) ∪ (T₁ \ S₁) := by simp [hx, hxT]
      exact (hc (S₁ \ T₁) (T₁ \ S₁) x hxn h3).le
  · -- x ∈ I, y ∈ C
    have e1 : T₁.erase y \ S₁.erase x = insert x ((T₁ \ S₁).erase y) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hz : z = x
      · subst hz; simp_all; rintro rfl; exact hyS hx
      · by_cases hz' : z = y
        · subst hz'; simp_all
        · simp [hz, hz']
    have e2 : S₁.erase x \ T₁.erase y = S₁ \ T₁ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
      by_cases hz : z = x
      · subst hz; simp_all
      · by_cases hz' : z = y
        · subst hz'; simp_all
        · simp [hz, hz']
    rw [e1, e2] at hd
    have hyC : y ∈ T₁ \ S₁ := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
    have h2 : v (insert y ((T₁ \ S₁).erase y)) ≤ v (insert x ((T₁ \ S₁).erase y)) :=
      exch hc hyx (by simp) (by simp [hx])
    rw [Finset.insert_erase hyC] at h2
    exact (lt_of_le_of_lt h2 hd).le
  · -- x ∈ D, y ∈ I
    have e1 : T₁.erase y \ S₁.erase x = T₁ \ S₁ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
      by_cases hz : z = x
      · subst hz; simp_all
      · by_cases hz' : z = y
        · subst hz'; simp_all
        · simp [hz, hz']
    have e2 : S₁.erase x \ T₁.erase y = insert y ((S₁ \ T₁).erase x) := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hz : z = y
      · subst hz; simp_all; rintro rfl; exact hxT hy
      · by_cases hz' : z = x
        · subst hz'; simp_all
        · simp [hz, hz']
    rw [e1, e2] at hd
    have hxD : x ∈ S₁ \ T₁ := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
    have h2 : v (insert y ((S₁ \ T₁).erase x)) ≤ v (insert x ((S₁ \ T₁).erase x)) :=
      exch hc hyx (by simp [hy]) (by simp)
    rw [Finset.insert_erase hxD] at h2
    exact (lt_of_lt_of_le hd h2).le
  · -- x ∈ D, y ∈ C
    have e1 : T₁.erase y \ S₁.erase x = (T₁ \ S₁).erase y := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
      by_cases hz : z = x
      · subst hz; simp_all
      · by_cases hz' : z = y
        · subst hz'; simp_all
        · simp [hz, hz']
    have e2 : S₁.erase x \ T₁.erase y = (S₁ \ T₁).erase x := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]
      by_cases hz : z = y
      · subst hz; simp_all
      · by_cases hz' : z = x
        · subst hz'; simp_all
        · simp [hz, hz']
    rw [e1, e2] at hd
    have hxD : x ∈ S₁ \ T₁ := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
    have hyC : y ∈ T₁ \ S₁ := Finset.mem_sdiff.mpr ⟨hy, hyS⟩
    have o1 := canc_union hc hd.le {y} (by rw [Finset.disjoint_singleton_left]; simp [hy])
    have o2 := canc_union hc hyx ((S₁ \ T₁).erase x) (by
      rw [Finset.disjoint_left]; intro z hz hz'
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_sdiff] at hz hz'
      rcases hz' with rfl | rfl <;> tauto)
    rw [Finset.union_comm {y}, Finset.union_comm {x}] at o2
    have e5 : (T₁ \ S₁).erase y ∪ {y} = T₁ \ S₁ := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hyC]
    have e6 : (S₁ \ T₁).erase x ∪ {x} = S₁ \ T₁ := by
      rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hxD]
    rw [e5] at o1
    rw [e6] at o2
    exact o1.trans o2

theorem A9_core {v : Finset G → ℝ} (hc : IsCancelable v) (S₁ S₂ T₁ T₂ : Finset G)
    (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂) (hsame : S₁ ∪ S₂ = T₁ ∪ T₂)
    (h1 : v S₁ ≤ v T₁) (h2 : v S₂ ≤ v S₁) (h3 : v T₂ ≤ v S₂)
    (hbal : |v S₁ - v S₂| < |v T₁ - v T₂|) (x y : G) (hx : x ∈ S₁) (hy : y ∈ T₁)
    (hxy : v (T₁.erase y) < v (S₁.erase x)) : v {x} < v {y} := by
  by_contra hcon
  have hyx := le_of_not_gt hcon
  have hCD := A9_CD hc hx hy hxy hyx
  have hmem : ∀ z, z ∈ S₁ ∨ z ∈ S₂ ↔ z ∈ T₁ ∨ z ∈ T₂ := by
    intro z; rw [← Finset.mem_union, ← Finset.mem_union, hsame]
  have dS := Finset.disjoint_left.mp hS
  have dT := Finset.disjoint_left.mp hT
  have e1 : S₂ \ T₂ = T₁ \ S₁ := by
    ext z; simp only [Finset.mem_sdiff]
    have := hmem z; have := @dS z; have := @dT z; tauto
  have e2 : T₂ \ S₂ = S₁ \ T₁ := by
    ext z; simp only [Finset.mem_sdiff]
    have := hmem z; have := @dS z; have := @dT z; tauto
  have k1 : v T₁ ≤ v S₁ := uncanc_diff hc hCD
  have k2 : v S₂ ≤ v T₂ := uncanc_diff hc (by rw [e1, e2]; exact hCD)
  have q1 : v S₁ = v T₁ := le_antisymm h1 k1
  have q2 : v S₂ = v T₂ := le_antisymm k2 h3
  rw [q1, q2] at hbal
  exact lt_irrefl _ hbal

end A9

end PkgA
end EFXMultigraph

open EFXMultigraph in
theorem solution {m : ℕ} (v : Finset (Fin m) → ℝ) (hnn : IsNonnegValuation v)
    (hmono : IsMonotoneValuation v) (hcanc : IsCancelable v) (S₁ S₂ T₁ T₂ : Finset (Fin m))
    (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂) (hsame : S₁ ∪ S₂ = T₁ ∪ T₂)
    (h1 : v S₁ ≤ v T₁) (h2 : v S₂ ≤ v S₁) (h3 : v T₂ ≤ v S₂)
    (hbal : |v S₁ - v S₂| < |v T₁ - v T₂|) (x y : Fin m) (hx : x ∈ S₁) (hy : y ∈ T₁)
    (hxy : v (T₁.erase y) < v (S₁.erase x)) :
    v {x} < v {y} :=
  PkgA.A9_core hcanc S₁ S₂ T₁ T₂ hS hT hsame h1 h2 h3 hbal x y hx hy hxy
