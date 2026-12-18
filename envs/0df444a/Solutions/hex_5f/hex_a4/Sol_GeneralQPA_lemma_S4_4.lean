-- Prove2me | solution 1 for GeneralQPA.lemma_S4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:30:02.168733+00:00
-- url     : https://prove2.me/submissions/8d1e4296-86f1-4c8a-99e3-37b8138f2c7a

import Mathlib
import Definitions.hex_b6.hex_5f.Def_GeneralQPA_PathGraphs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open GeneralQPA

namespace PGC

variable {d : ℕ}

/-- Rank counting on an initial segment. -/
lemma rank_eq (b : Fin d) (f : Fin d → ℕ) (hle : ∀ a, a ≤ b → f a ≤ b.val)
    (hinj : ∀ a a', a ≤ b → a' ≤ b → f a = f a' → a = a') (a : Fin d) (ha : a ≤ b) :
    f a = ((Finset.Iic b).filter (fun a' => f a' < f a)).card := by
  have hS : (Finset.Iic b).card = b.val + 1 := Fin.card_Iic b
  have hinjOn : Set.InjOn f (Finset.Iic b : Set (Fin d)) := by
    intro x hx y hy hxy
    exact hinj x y (Finset.mem_Iic.mp hx) (Finset.mem_Iic.mp hy) hxy
  have himg : (Finset.Iic b).image f = Finset.range (b.val + 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨a', ha', rfl⟩ := hv
      rw [Finset.mem_range]
      have := hle a' (Finset.mem_Iic.mp ha')
      omega
    · rw [Finset.card_image_of_injOn hinjOn, hS, Finset.card_range]
  have hpre : ((Finset.Iic b).filter (fun a' => f a' < f a)).image f = Finset.range (f a) := by
    ext v
    rw [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨a', ha', rfl⟩
      exact (Finset.mem_filter.mp ha').2
    · intro hv
      have hv' : v ∈ Finset.range (b.val + 1) := by
        rw [Finset.mem_range]
        have := hle a ha
        omega
      rw [← himg, Finset.mem_image] at hv'
      obtain ⟨a', ha', rfl⟩ := hv'
      exact ⟨a', Finset.mem_filter.mpr ⟨ha', hv⟩, rfl⟩
  have hinjOn' : Set.InjOn f (((Finset.Iic b).filter (fun a' => f a' < f a)) : Set (Fin d)) := by
    intro x hx y hy hxy
    exact hinjOn (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  have := Finset.card_image_of_injOn hinjOn'
  rw [hpre, Finset.card_range] at this
  exact this

lemma le_next (b : Fin d) (h : b.val + 1 < d) : b ≤ nextRow b h := by
  rw [Fin.le_def]; simp [nextRow]

lemma order_step {γ : Fin d → Fin d → ℕ} (hγ : IsPathGraph γ) (b : Fin d) (h : b.val + 1 < d)
    (a a' : Fin d) (ha : a ≤ b) (ha' : a' ≤ b) :
    γ a b < γ a' b ↔ γ a (nextRow b h) < γ a' (nextRow b h) := by
  have hb := le_next b h
  have s1 := hγ.2.2.1 a b h ha
  have s2 := hγ.2.2.1 a' b h ha'
  have fwd : ∀ x y : Fin d, x ≤ b → y ≤ b → γ x b < γ y b →
      γ x (nextRow b h) < γ y (nextRow b h) := by
    intro x y hx hy hlt
    have t1 := hγ.2.2.1 x b h hx
    have t2 := hγ.2.2.1 y b h hy
    by_contra hge
    have heq : γ x (nextRow b h) = γ y (nextRow b h) := by omega
    have := hγ.2.2.2 x y (nextRow b h) (le_trans hx hb) (le_trans hy hb) heq
    subst this
    exact lt_irrefl _ hlt
  constructor
  · exact fwd a a' ha ha'
  · intro hlt
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with h1 | h1
    · have := fwd a' a ha' ha h1
      omega
    · have := hγ.2.2.2 a' a b ha' ha h1
      subst this
      exact lt_irrefl _ hlt

def topF (hd : 1 ≤ d) : Fin d := ⟨d - 1, by omega⟩

lemma le_top (hd : 1 ≤ d) (b : Fin d) : b ≤ topF hd := by
  rw [Fin.le_def]; simp [topF]; omega

lemma order_top {γ : Fin d → Fin d → ℕ} (hγ : IsPathGraph γ) (hd : 1 ≤ d) :
    ∀ k : ℕ, ∀ b : Fin d, b.val + k = d - 1 → ∀ a a' : Fin d, a ≤ b → a' ≤ b →
      (γ a b < γ a' b ↔ γ a (topF hd) < γ a' (topF hd)) := by
  intro k
  induction k with
  | zero =>
    intro b hb a a' ha ha'
    have : b = topF hd := by ext; simp [topF]; omega
    rw [this]
  | succ k ih =>
    intro b hb a a' ha ha'
    have h : b.val + 1 < d := by omega
    rw [order_step hγ b h a a' ha ha']
    exact ih (nextRow b h) (by simp [nextRow]; omega) a a'
      (le_trans ha (le_next b h)) (le_trans ha' (le_next b h))

/-- (C1): a path graph is determined by its top-level rows. -/
lemma rank_top {γ : Fin d → Fin d → ℕ} (hγ : IsPathGraph γ) (hd : 1 ≤ d) (a b : Fin d)
    (hab : a ≤ b) :
    γ a b = ((Finset.Iic b).filter (fun a' => γ a' (topF hd) < γ a (topF hd))).card := by
  rw [rank_eq b (fun x => γ x b) (fun x hx => hγ.2.1 x b hx)
    (fun x y hx hy hxy => hγ.2.2.2 x y b hx hy hxy) a hab]
  congr 1
  apply Finset.filter_congr
  intro a' ha'
  exact order_top hγ hd (d - 1 - b.val) b (by have := b.isLt; omega) a' a
    (Finset.mem_Iic.mp ha') hab

lemma top_inj {γ : Fin d → Fin d → ℕ} (hγ : IsPathGraph γ) (hd : 1 ≤ d) (a a' : Fin d)
    (h : γ a (topF hd) = γ a' (topF hd)) : a = a' :=
  hγ.2.2.2 a a' (topF hd) (le_top hd a) (le_top hd a') h

/-- (C2): edge types are top-level comparisons. -/
lemma backslash_iff {γ : Fin d → Fin d → ℕ} (hγ : IsPathGraph γ) (hd : 1 ≤ d) (e : Edge d) :
    IsBackslash γ e ↔ γ e.1.1 (topF hd) < γ e.1.2 (topF hd) := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  simp only at hab
  unfold IsBackslash Edge.prevLevel
  simp only
  set b0 : Fin d := ⟨b.val - 1, by have := b.isLt; omega⟩ with hb0
  have hab0 : a ≤ b0 := by rw [Fin.le_def]; simp [hb0]; rw [Fin.lt_def] at hab; omega
  have hab' : a ≤ b := le_of_lt hab
  rw [rank_top hγ hd a b hab', rank_top hγ hd a b0 hab0]
  have hIic : Finset.Iic b = insert b (Finset.Iic b0) := by
    ext x
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, hb0]
    rw [Fin.lt_def] at hab
    constructor
    · intro hx
      by_cases hxb : x = b
      · left; exact hxb
      · right
        have : x.val ≠ b.val := fun h => hxb (Fin.ext h)
        omega
    · rintro (rfl | hx)
      · exact le_refl _
      · omega
  have hb_notin : b ∉ Finset.Iic b0 := by
    simp only [Finset.mem_Iic, Fin.le_def, hb0]
    rw [Fin.lt_def] at hab
    omega
  rw [hIic, Finset.filter_insert]
  have hne : γ a (topF hd) ≠ γ b (topF hd) := by
    intro h
    have := top_inj hγ hd a b h
    subst this
    exact lt_irrefl _ hab
  split_ifs with hlt
  · rw [Finset.card_insert_of_notMem (fun h => hb_notin (Finset.mem_filter.mp h).1)]
    constructor
    · intro h; omega
    · intro h; omega
  · constructor
    · intro _; omega
    · intro _; rfl

/-- The canonical path graph of a strict order key. -/
noncomputable def canon (κ : Fin d → ℝ) : Fin d → Fin d → ℕ := fun a b =>
  if a ≤ b then ((Finset.Iic b).filter (fun a' => κ a' < κ a)).card else 0

lemma canon_card_le (κ : Fin d → ℝ) (a b : Fin d) (hab : a ≤ b) :
    ((Finset.Iic b).filter (fun a' => κ a' < κ a)).card ≤ b.val := by
  have hsub : (Finset.Iic b).filter (fun a' => κ a' < κ a) ⊆ (Finset.Iic b).erase a := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase]
    exact ⟨fun h => by subst h; exact lt_irrefl _ hx.2, hx.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_Iic.mpr hab), Fin.card_Iic] at this
  omega

lemma canon_strict (κ : Fin d → ℝ) (b : Fin d) (a a' : Fin d) (ha : a ≤ b) (ha' : a' ≤ b)
    (hlt : κ a < κ a') :
    ((Finset.Iic b).filter (fun x => κ x < κ a)).card <
      ((Finset.Iic b).filter (fun x => κ x < κ a')).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha, hlt⟩, ?_⟩
    intro h
    exact lt_irrefl _ (Finset.mem_filter.mp h).2
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hlt⟩

lemma canon_mono (κ : Fin d → ℝ) (b : Fin d) (a a' : Fin d) (hle : κ a ≤ κ a') :
    ((Finset.Iic b).filter (fun x => κ x < κ a)).card ≤
      ((Finset.Iic b).filter (fun x => κ x < κ a')).card := by
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩

lemma canon_isPathGraph (κ : Fin d → ℝ) (hκ : Function.Injective κ) : IsPathGraph (canon κ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hba
    simp only [canon]
    rw [if_neg (not_le.mpr hba)]
  · intro a b hab
    simp only [canon]
    rw [if_pos hab]
    exact canon_card_le κ a b hab
  · intro a b h hab
    simp only [canon]
    have hab' : a ≤ nextRow b h := le_trans hab (le_next b h)
    rw [if_pos hab, if_pos hab']
    have hIic : Finset.Iic (nextRow b h) = insert (nextRow b h) (Finset.Iic b) := by
      ext x
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, nextRow]
      constructor
      · intro hx
        by_cases hxb : x.val = b.val + 1
        · left; exact Fin.ext hxb
        · right; omega
      · rintro (rfl | hx)
        · simp
        · omega
    have hnotin : nextRow b h ∉ Finset.Iic b := by
      simp [Finset.mem_Iic, Fin.le_def, nextRow]
    rw [hIic, Finset.filter_insert]
    split_ifs
    · right
      rw [Finset.card_insert_of_notMem (fun hh => hnotin (Finset.mem_filter.mp hh).1)]
    · left; rfl
  · intro a a' b ha ha' heq
    simp only [canon] at heq
    rw [if_pos ha, if_pos ha'] at heq
    by_contra hne
    have hk : κ a ≠ κ a' := fun h => hne (hκ h)
    rcases lt_or_gt_of_ne hk with h | h
    · have := canon_strict κ b a a' ha ha' h
      omega
    · have := canon_strict κ b a' a ha' ha h
      omega

lemma canon_top (κ : Fin d → ℝ) (hd : 1 ≤ d) (a : Fin d) :
    canon κ a (topF hd) = (Finset.univ.filter (fun a' => κ a' < κ a)).card := by
  simp only [canon]
  rw [if_pos (le_top hd a)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨le_top hd x, h⟩⟩

/-- Two path graphs with the same top-level order coincide. -/
lemma eq_of_top_order {γ γ' : Fin d → Fin d → ℕ} (hγ : IsPathGraph γ) (hγ' : IsPathGraph γ')
    (hd : 1 ≤ d)
    (h : ∀ a a', γ a (topF hd) < γ a' (topF hd) ↔ γ' a (topF hd) < γ' a' (topF hd)) :
    γ = γ' := by
  funext a b
  by_cases hab : a ≤ b
  · rw [rank_top hγ hd a b hab, rank_top hγ' hd a b hab]
    congr 1
    apply Finset.filter_congr
    intro x _
    exact h x a
  · push Not at hab
    rw [hγ.1 a b hab, hγ'.1 a b hab]

end PGC

open PGC in
theorem solution {d : ℕ} (hd : 1 ≤ d) (π : Equiv.Perm (Fin d)) :
    (∃! γ : Fin d → Fin d → ℕ,
        IsPathGraph γ ∧ ∀ a : Fin d, γ a ⟨d - 1, by omega⟩ = (π.symm a).val) ∧
      ∀ γ : Fin d → Fin d → ℕ, IsPathGraph γ →
        ((∀ a : Fin d, γ a ⟨d - 1, by omega⟩ = (π.symm a).val) ↔
          ∀ e : Edge d, (IsBackslash γ e ↔ π.symm e.1.1 < π.symm e.1.2)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin d → ℝ, κ = fun a => ((π.symm a).val : ℝ) := ⟨_, rfl⟩
  have hκinj : Function.Injective κ := by
    intro a a' h
    rw [hκ] at h
    simp only [Nat.cast_inj] at h
    exact π.symm.injective (Fin.ext h)
  have hκlt : ∀ a a', κ a < κ a' ↔ π.symm a < π.symm a' := by
    intro a a'; rw [hκ]; simp only [Nat.cast_lt, Fin.lt_def]
  have hrank : ∀ a, (Finset.univ.filter (fun a' => κ a' < κ a)).card = (π.symm a).val := by
    intro a
    have : (Finset.univ.filter (fun a' => κ a' < κ a)).image π.symm = Finset.Iio (π.symm a) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
        hκlt]
      constructor
      · rintro ⟨a', h, rfl⟩; exact h
      · intro h; exact ⟨π x, by simpa using h, by simp⟩
    rw [← Fin.card_Iio, ← this, Finset.card_image_of_injective _ π.symm.injective]
  constructor
  · refine ⟨canon κ, ⟨canon_isPathGraph κ hκinj, fun a => ?_⟩, ?_⟩
    · show canon κ a (topF hd) = (π.symm a).val
      rw [canon_top κ hd a, hrank]
    · rintro γ ⟨hγ, htopγ⟩
      have hγtop : ∀ a, γ a (topF hd) = (π.symm a).val := fun a => htopγ a
      apply eq_of_top_order hγ (canon_isPathGraph κ hκinj) hd
      intro a a'
      rw [hγtop, hγtop, canon_top, canon_top, hrank, hrank]
  · intro γ hγ
    constructor
    · intro htopγ e
      have hγtop : ∀ a, γ a (topF hd) = (π.symm a).val := fun a => htopγ a
      rw [backslash_iff hγ hd e, hγtop, hγtop, Fin.lt_def]
    · intro hedge a
      have hagree : ∀ x y : Fin d, γ x (topF hd) < γ y (topF hd) ↔ π.symm x < π.symm y := by
        intro x y
        rcases lt_trichotomy x y with hxy | rfl | hxy
        · have := hedge ⟨(x, y), hxy⟩
          rw [backslash_iff hγ hd] at this
          exact this
        · simp
        · have := hedge ⟨(y, x), hxy⟩
          rw [backslash_iff hγ hd] at this
          simp only at this
          have hne : x ≠ y := ne_of_gt hxy
          constructor
          · intro h
            have h1 : ¬ γ y (topF hd) < γ x (topF hd) := not_lt.mpr (le_of_lt h)
            rw [this] at h1
            have h2 : π.symm x ≠ π.symm y := fun h' => hne (π.symm.injective h')
            push Not at h1
            exact lt_of_le_of_ne h1 h2
          · intro h
            have h1 : ¬ π.symm y < π.symm x := not_lt.mpr (le_of_lt h)
            rw [← this] at h1
            have h2 : γ x (topF hd) ≠ γ y (topF hd) := fun h' => hne (top_inj hγ hd x y h')
            push Not at h1
            exact lt_of_le_of_ne h1 h2
      show γ a (topF hd) = (π.symm a).val
      rw [rank_top hγ hd a (topF hd) (le_top hd a), ← hrank a]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_univ, true_and, hagree, hκlt]
      exact ⟨fun h => h.2, fun h => ⟨le_top hd x, h⟩⟩
