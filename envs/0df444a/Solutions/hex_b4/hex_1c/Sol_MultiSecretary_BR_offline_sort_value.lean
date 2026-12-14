-- Prove2me | solution 1 for MultiSecretary.BR.offline_sort_value
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:13:52.164572+00:00
-- url     : https://prove2.me/submissions/8a92603b-777e-48dd-bc92-691175f0f763

import Mathlib
import Definitions.hex_48.hex_cc.Def_MultiSecretary_BR_Model
set_option autoImplicit false
namespace MultiSecretary.BR
open Finset

lemma abel_aux : ∀ (M : ℕ) (a N c : ℕ → ℝ) (δ A : ℝ), 0 ≤ δ → 0 ≤ A →
    (∀ j, j < M → 0 ≤ a j) → (∀ j, j < M → a j ≤ A) →
    (∀ i j, i ≤ j → j < M → a j ≤ a i) →
    (∀ l, l ≤ M → ∑ j ∈ range l, N j ≤ δ + ∑ j ∈ range l, c j) →
    ∑ j ∈ range M, a j * N j ≤ ∑ j ∈ range M, a j * c j + A * δ := by
  intro M
  induction M with
  | zero => intro a N c δ A h0 hA _ _ _ _; simp; positivity
  | succ M ih =>
    intro a N c δ A hδ hA hnn hle hanti hpre
    have h1 := hpre 1 (by omega)
    simp only [sum_range_one] at h1
    have ih' := ih (fun j => a (j+1)) (fun j => N (j+1)) (fun j => c (j+1))
      (δ + c 0 - N 0) (a 0) (by linarith) (hnn 0 (by omega))
      (fun j hj => hnn (j+1) (by omega))
      (fun j hj => hanti 0 (j+1) (by omega) (by omega))
      (fun i j hij hj => hanti (i+1) (j+1) (by omega) (by omega))
      (fun l hl => by
        have := hpre (l+1) (by omega)
        rw [sum_range_succ', sum_range_succ'] at this
        linarith)
    rw [sum_range_succ', sum_range_succ']
    have h2 : a 0 * δ ≤ A * δ := mul_le_mul_of_nonneg_right (hle 0 (by omega)) hδ
    nlinarith

lemma conv_sum {β : Type*} [AddCommMonoid β] {m : ℕ} (g : Fin m → β) (l : ℕ) (hl : l ≤ m) :
    ∑ i ∈ range l, (if h : i < m then g ⟨i, h⟩ else 0) =
      ∑ i ∈ univ.filter (fun i : Fin m => i.val < l), g i := by
  rw [sum_filter]
  have := Fin.sum_univ_eq_sum_range
    (fun i : ℕ => if i < l then (if h : i < m then g ⟨i, h⟩ else 0) else 0) m
  have h2 : ∑ i ∈ range m, (if i < l then (if h : i < m then g ⟨i, h⟩ else 0) else 0)
      = ∑ i ∈ range l, (if h : i < m then g ⟨i, h⟩ else 0) := by
    rw [← sum_filter]
    apply sum_congr
    · ext i; simp; omega
    · intros; rfl
  rw [← h2, ← this]
  apply sum_congr rfl
  intro i _
  simp

lemma abelFin {m : ℕ} (a : Fin m → ℝ) (ha : Antitone a) (hnn : ∀ j, 0 ≤ a j)
    (N c : Fin m → ℕ)
    (hpre : ∀ l, l ≤ m → ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), N j
        ≤ ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), c j) :
    ∑ j, a j * (N j : ℝ) ≤ ∑ j, a j * (c j : ℝ) := by
  classical
  by_cases hm : m = 0
  · subst hm; simp
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  set af : ℕ → ℝ := fun i => if h : i < m then a ⟨i, h⟩ else 0 with haf
  set Nf : ℕ → ℝ := fun i => if h : i < m then (N ⟨i, h⟩ : ℝ) else 0 with hNf
  set cf : ℕ → ℝ := fun i => if h : i < m then (c ⟨i, h⟩ : ℝ) else 0 with hcf
  have key := abel_aux m af Nf cf 0 (a ⟨0, hm'⟩) le_rfl (hnn _) 
    (fun j hj => by simp [haf, hj, hnn])
    (fun j hj => by simp only [haf, hj, dite_true]; exact ha (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    (fun i j hij hj => by
      simp only [haf, hj, dite_true, show i < m by omega]
      exact ha (Fin.mk_le_mk.mpr hij))
    (fun l hl => by
      rw [zero_add]
      have e1 := conv_sum (fun i => (N i : ℝ)) l hl
      have e2 := conv_sum (fun i => (c i : ℝ)) l hl
      rw [e1, e2]
      have := hpre l hl
      exact_mod_cast this)
  have e3 := Fin.sum_univ_eq_sum_range (fun i => af i * Nf i) m
  have e4 := Fin.sum_univ_eq_sum_range (fun i => af i * cf i) m
  have e5 : ∑ j : Fin m, af j * Nf j = ∑ j, a j * (N j : ℝ) := by
    apply sum_congr rfl; intro j _; simp [haf, hNf]
  have e6 : ∑ j : Fin m, af j * cf j = ∑ j, a j * (c j : ℝ) := by
    apply sum_congr rfl; intro j _; simp [haf, hcf]
  rw [e5] at e3; rw [e6] at e4
  rw [e3, e4]; simpa using key


lemma Z_eq {m n : ℕ} (x : Fin n → Fin m) (j : Fin m) :
    Z n j x = (univ.filter (fun t : Fin n => x t = j)).card := by
  unfold Z
  congr 1
  ext t; simp [t.2]

lemma split_succ {m : ℕ} (g : Fin m → ℕ) (l : ℕ) (hl : l < m) :
    ∑ i ∈ univ.filter (fun i : Fin m => i.val < l + 1), g i
      = ∑ i ∈ univ.filter (fun i : Fin m => i.val < l), g i + g ⟨l, hl⟩ := by
  have : univ.filter (fun i : Fin m => i.val < l + 1)
      = insert ⟨l, hl⟩ (univ.filter (fun i : Fin m => i.val < l)) := by
    ext i; simp [Fin.ext_iff]; omega
  rw [this, sum_insert (by simp), add_comm]

lemma off_prefix {m n : ℕ} (x : Fin n → Fin m) (k : ℕ) :
    ∀ l, l ≤ m → ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), offCount k n j x
      = min k (∑ j ∈ univ.filter (fun i : Fin m => i.val < l), Z n j x) := by
  intro l
  induction l with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    have hl' : l < m := by omega
    rw [split_succ _ l hl', split_succ _ l hl', ih (by omega)]
    have : offCount k n ⟨l, hl'⟩ x = min (Z n ⟨l, hl'⟩ x)
        (k - ∑ j ∈ univ.filter (fun i : Fin m => i.val < l), Z n j x) := by
      unfold offCount
      rfl
    rw [this]
    omega

lemma val_eq {m n : ℕ} (a : Fin m → ℝ) (x : Fin n → Fin m) (s : Fin n → Bool) :
    ∑ t, (if s t = true then a (x t) else 0)
      = ∑ j, a j * ((((univ.filter (fun t => s t = true)).filter (fun t => x t = j)).card : ℕ) : ℝ) := by
  rw [← sum_filter]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun t => s t = true)) (t := univ)
    (g := x) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro j _
  rw [sum_congr rfl (g := fun _ => a j)]
  · simp [mul_comm]
  · intro t ht
    simp only [mem_filter] at ht
    rw [ht.2]

lemma pointwise {m : ℕ} (a : Fin m → ℝ) (ha : Antitone a) (hnn : ∀ j, 0 ≤ a j) (n k : ℕ)
    (x : Fin n → Fin m)
    (hne : (univ.filter (fun s : Fin n → Bool => (univ.filter (fun t => s t = true)).card ≤ k)).Nonempty) :
    (univ.filter (fun s : Fin n → Bool => (univ.filter (fun t => s t = true)).card ≤ k)).sup' hne
      (fun s => ∑ t, if s t = true then a (x t) else 0)
      = ∑ j, a j * (offCount k n j x : ℝ) := by
  apply le_antisymm
  · apply sup'_le
    intro s hs
    rw [mem_filter] at hs
    rw [val_eq]
    apply abelFin a ha hnn
    intro l hl
    rw [off_prefix x k l hl]
    apply le_min
    · calc ∑ j ∈ univ.filter (fun i : Fin m => i.val < l),
            ((univ.filter (fun t => s t = true)).filter (fun t => x t = j)).card
          ≤ ∑ j, ((univ.filter (fun t => s t = true)).filter (fun t => x t = j)).card :=
            sum_le_sum_of_subset (filter_subset _ _)
        _ = (univ.filter (fun t => s t = true)).card :=
            (card_eq_sum_card_fiberwise (f := x) (fun _ _ => mem_univ _)).symm
        _ ≤ k := hs.2
    · apply sum_le_sum
      intro j _
      rw [Z_eq]
      apply card_le_card
      intro t ht
      simp only [mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
  · have hc : ∀ j, offCount k n j x ≤ (univ.filter (fun t : Fin n => x t = j)).card := by
      intro j
      rw [← Z_eq]
      exact min_le_left _ _
    choose T hT hTc using fun j => exists_subset_card_eq (hc j)
    let s : Fin n → Bool := fun t => decide (t ∈ T (x t))
    have hcls : ∀ j, ((univ.filter (fun t => s t = true)).filter (fun t => x t = j)).card
        = offCount k n j x := by
      intro j
      rw [← hTc j]
      congr 1
      ext t
      simp only [mem_filter, mem_univ, true_and, s, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h2] at h1; exact h1
      · intro h
        have := hT j h
        simp only [mem_filter, mem_univ, true_and] at this
        exact ⟨by rw [this]; exact h, this⟩
    have hcard : (univ.filter (fun t => s t = true)).card ≤ k := by
      rw [card_eq_sum_card_fiberwise (f := x) (t := univ) (fun _ _ => mem_univ _)]
      simp_rw [hcls]
      have := off_prefix x k m le_rfl
      have hf : univ.filter (fun i : Fin m => i.val < m) = univ := by
        ext i; simp
      rw [hf] at this
      rw [this]
      exact min_le_left _ _
    calc ∑ j, a j * (offCount k n j x : ℝ)
        = ∑ t, (if s t = true then a (x t) else 0) := by
          rw [val_eq]
          apply sum_congr rfl
          intro j _
          rw [hcls]
      _ ≤ _ := le_sup' (f := fun s' : Fin n → Bool => ∑ t, if s' t = true then a (x t) else 0)
            (b := s) (mem_filter.mpr ⟨mem_univ _, hcard⟩)


theorem main {m : ℕ} (I : Instance m) (n k : ℕ) (hk : k ≤ n) :
    I.Voff n k = ∑ j, I.a j * I.E (fun x : Fin n → Fin m => (offCount k n j x : ℝ)) := by
  unfold Instance.Voff Instance.E
  refine (sum_congr rfl (fun x _ => congrArg (fun r => I.weight x * r)
    (pointwise I.a I.a_anti.antitone (fun j => (I.a_pos j).le) n k x _))).trans ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  ring

end MultiSecretary.BR

theorem solution {m : ℕ} (I : MultiSecretary.BR.Instance m) (n k : ℕ) (hk : k ≤ n) :
    I.Voff n k = ∑ j, I.a j * I.E (fun x : Fin n → Fin m => (MultiSecretary.BR.offCount k n j x : ℝ)) :=
  MultiSecretary.BR.main I n k hk
