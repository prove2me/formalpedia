-- Prove2me | solution 1 for Pankov2026.prop1
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T15:46:59.4347+00:00
-- url     : https://prove2.me/submissions/e6157b8a-c951-42ab-99e1-496e386e54d7

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

open Pankov2026

namespace PankovSolB

/-- Doubling map `𝔽₂^n → 𝔽₂^{2n+1}`: index `0` gets `0`, indices `2t+1, 2t+2` get `x t`. -/
def bar {n : ℕ} (x : Fin n → ZMod 2) : Fin (2 * n + 1) → ZMod 2 :=
  fun j => if h : j.val = 0 then 0 else x ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩

def e0 (n : ℕ) : Fin n → ZMod 2 := fun j => if j.val = 0 then 1 else 0

def sA (N : ℕ) : Fin N → ZMod 2 := fun j => if j.val % 2 = 0 then 1 else 0

def sB (N : ℕ) : Fin N → ZMod 2 :=
  fun j => if j.val = 1 ∨ (j.val % 2 = 0 ∧ j.val ≠ 2) then 1 else 0

def cols {k n : ℕ} (M : Fin k → Fin n → ZMod 2) (j : Fin n) : Fin k → ZMod 2 := fun i => M i j

def Inv (k n : ℕ) (M M' : Fin k → Fin n → ZMod 2) : Prop :=
  (∀ j, cols M j ≠ 0) ∧ Function.Injective (cols M) ∧
  (∀ j, cols M' j ≠ 0) ∧ Function.Injective (cols M') ∧
  ∀ (a b : Fin k → ZMod 2) (c : ZMod 2),
    (∑ i, a i • M i) + (∑ i, b i • M' i) = c • e0 n → a = 0 ∧ b = 0 ∧ c = 0

def ext {k n : ℕ} (M : Fin k → Fin n → ZMod 2) (s : Fin (2 * n + 1) → ZMod 2) :
    Fin (k + 1) → Fin (2 * n + 1) → ZMod 2 :=
  fun i => if h : i.val < k then bar (M ⟨i.val, h⟩) else s

lemma ext_castSucc {k n : ℕ} (M : Fin k → Fin n → ZMod 2) (s : Fin (2 * n + 1) → ZMod 2)
    (i : Fin k) : ext M s i.castSucc = bar (M i) := by
  simp [ext]

lemma ext_last {k n : ℕ} (M : Fin k → Fin n → ZMod 2) (s : Fin (2 * n + 1) → ZMod 2) :
    ext M s (Fin.last k) = s := by
  simp [ext]

lemma sum_ext_apply {k n : ℕ} (M : Fin k → Fin n → ZMod 2) (s : Fin (2 * n + 1) → ZMod 2)
    (a : Fin (k + 1) → ZMod 2) (j : Fin (2 * n + 1)) :
    (∑ i, a i • ext M s i) j =
      bar (∑ i : Fin k, a i.castSucc • M i) j + a (Fin.last k) * s j := by
  rw [Fin.sum_univ_castSucc]
  simp only [ext_castSucc, ext_last, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  unfold bar
  split_ifs <;> simp [Finset.sum_apply]

lemma cols_ext_nonzero {k n : ℕ} (M : Fin k → Fin n → ZMod 2) (s : Fin (2 * n + 1) → ZMod 2)
    (hM : ∀ j, cols M j ≠ 0) (hs0 : ∀ j : Fin (2 * n + 1), j.val = 0 → s j = 1) :
    ∀ j, cols (ext M s) j ≠ 0 := by
  intro j h
  by_cases hj : j.val = 0
  · have := congrFun h (Fin.last k)
    simp [cols, ext_last, hs0 j hj] at this
  · apply hM ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩
    funext i
    have := congrFun h i.castSucc
    simpa [cols, ext_castSucc, bar, hj] using this

lemma cols_ext_inj {k n : ℕ} (M : Fin k → Fin n → ZMod 2) (s : Fin (2 * n + 1) → ZMod 2)
    (hM : ∀ j, cols M j ≠ 0) (hMi : Function.Injective (cols M))
    (hs0 : ∀ j : Fin (2 * n + 1), j.val = 0 → s j = 1)
    (hs : ∀ j1 j2 : Fin (2 * n + 1), j1.val ≠ 0 → j2.val ≠ 0 →
      (j1.val - 1) / 2 = (j2.val - 1) / 2 → s j1 = s j2 → j1 = j2) :
    Function.Injective (cols (ext M s)) := by
  intro j1 j2 h
  have hl := congrFun h (Fin.last k)
  have hc : ∀ i : Fin k, bar (M i) j1 = bar (M i) j2 := fun i => by
    have := congrFun h i.castSucc
    simpa [cols, ext_castSucc] using this
  simp only [cols, ext_last] at hl
  by_cases h1 : j1.val = 0 <;> by_cases h2 : j2.val = 0
  · exact Fin.ext (by omega)
  · exfalso
    apply hM ⟨(j2.val - 1) / 2, by have := j2.isLt; omega⟩
    funext i
    have := hc i
    simp [bar, h1, h2] at this
    simpa [cols] using this.symm
  · exfalso
    apply hM ⟨(j1.val - 1) / 2, by have := j1.isLt; omega⟩
    funext i
    have := hc i
    simp [bar, h1, h2] at this
    simpa [cols] using this
  · apply hs j1 j2 h1 h2 _ hl
    have : cols M ⟨(j1.val - 1) / 2, by have := j1.isLt; omega⟩ =
        cols M ⟨(j2.val - 1) / 2, by have := j2.isLt; omega⟩ := by
      funext i
      have := hc i
      simpa [bar, h1, h2, cols] using this
    have := congrArg Fin.val (hMi this)
    simpa using this

lemma z2_eq_of_add {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert x y; decide

lemma z2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma step {k n : ℕ} (hn : 0 < n) (M M' : Fin k → Fin n → ZMod 2) (h : Inv k n M M') :
    Inv (k + 1) (2 * n + 1) (ext M (sA _)) (ext M' (sB _)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hA0 : ∀ j : Fin (2 * n + 1), j.val = 0 → sA _ j = 1 := by
    intro j hj; simp [sA, hj]
  have hB0 : ∀ j : Fin (2 * n + 1), j.val = 0 → sB _ j = 1 := by
    intro j hj; simp [sB, hj]
  refine ⟨cols_ext_nonzero M _ h1 hA0, cols_ext_inj M _ h1 h2 hA0 ?_,
    cols_ext_nonzero M' _ h3 hB0, cols_ext_inj M' _ h3 h4 hB0 ?_, ?_⟩
  · intro j1 j2 a1 a2 a3 a4
    apply Fin.ext
    simp only [sA] at a4
    split_ifs at a4 <;> first | omega | (exfalso; revert a4; decide)
  · intro j1 j2 a1 a2 a3 a4
    apply Fin.ext
    simp only [sB] at a4
    split_ifs at a4 <;> first | omega | (exfalso; revert a4; decide)
  · intro a b c hE
    set w : Fin n → ZMod 2 :=
      (∑ i : Fin k, a i.castSucc • M i) + (∑ i : Fin k, b i.castSucc • M' i) with hw
    have key : ∀ j : Fin (2 * n + 1),
        (if j.val = 0 then 0 else w ⟨(j.val - 1) / 2, by have := j.isLt; omega⟩)
          + a (Fin.last k) * sA _ j + b (Fin.last k) * sB _ j = c * e0 _ j := by
      intro j
      have := congrFun hE j
      simp only [Pi.add_apply, sum_ext_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      by_cases hj : j.val = 0
      · simp [hj, bar]
      · simp [hj, bar, hw]
        ring
    have k0 := key ⟨0, by omega⟩
    have k1 := key ⟨1, by omega⟩
    have k2 := key ⟨2, by omega⟩
    simp [sA, sB, e0] at k0 k1 k2
    have hab : a (Fin.last k) = b (Fin.last k) := by
      have := k1.symm ▸ k2
      have e1 := z2_eq_of_add k1
      have e2 := z2_eq_of_add k2
      rw [← e1, ← e2]
    have hc : c = 0 := by rw [← k0, hab, z2_add_self]
    have hwe : w = a (Fin.last k) • e0 n := by
      funext t
      by_cases ht : t.val = 0
      · have e2 := z2_eq_of_add k2
        have : t = ⟨0, hn⟩ := Fin.ext ht
        subst this
        simpa [e0] using e2
      · have := key ⟨2 * t.val + 1, by have := t.isLt; omega⟩
        have h' : ¬ (2 * t.val + 1 = 1) := by omega
        simp [sA, sB, e0, hc, h'] at this
        simp [ht, e0] at this ⊢
        exact this
    obtain ⟨ha, hb, hl⟩ := h5 _ _ _ hwe
    refine ⟨?_, ?_, hc⟩
    · funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hl
      · simpa using congrFun ha i
    · funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [← hab] using hl
      · simpa using congrFun hb i

def B0 : Fin 3 → Fin 7 → ZMod 2 :=
  ![![1, 1, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 1, 1, 0], ![0, 1, 1, 0, 0, 1, 1]]

def B1 : Fin 3 → Fin 7 → ZMod 2 :=
  ![![1, 1, 0, 0, 0, 1, 1], ![1, 1, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 1, 1, 0]]

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
lemma base : Inv 3 7 B0 B1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro a b c h
  simp only [Fin.sum_univ_three] at h
  have key : ∀ a0 a1 a2 b0 b1 b2 c : ZMod 2,
      (∀ j : Fin 7, a0 * B0 0 j + a1 * B0 1 j + a2 * B0 2 j + (b0 * B1 0 j + b1 * B1 1 j + b2 * B1 2 j)
        = c * e0 7 j) →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ c = 0 := by
    unfold B0 B1 e0
    decide
  obtain ⟨p0, p1, p2, q0, q1, q2, hc⟩ := key _ _ _ _ _ _ _ (fun j => by simpa using congrFun h j)
  refine ⟨?_, ?_, hc⟩
  · funext i; fin_cases i <;> simpa
  · funext i; fin_cases i <;> simpa

lemma main (k : ℕ) (hk : 3 ≤ k) : ∃ M M' : Fin k → Fin (2 ^ k - 1) → ZMod 2, Inv k _ M M' := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨B0, B1, base⟩
  | succ k hk ih =>
    obtain ⟨M, M', h⟩ := ih
    have hn : 0 < 2 ^ k - 1 := by
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have e : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have := step hn M M' h
    have hex : ∃ M M' : Fin (k + 1) → Fin (2 * (2 ^ k - 1) + 1) → ZMod 2,
        Inv (k + 1) _ M M' := ⟨_, _, this⟩
    rw [e] at hex
    exact hex

lemma toSimplex {k n : ℕ} (hn : n = 2 ^ k - 1) (M M' : Fin k → Fin n → ZMod 2)
    (h : Inv k n M M') :
    IsSimplexCode k (Submodule.span (ZMod 2) (Set.range M)) ∧
    IsSimplexCode k (Submodule.span (ZMod 2) (Set.range M')) ∧
    Submodule.span (ZMod 2) (Set.range M) ⊓ Submodule.span (ZMod 2) (Set.range M') = ⊥ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨hn, M, ?_, rfl, fun j => h1 j, h2⟩, ⟨hn, M', ?_, rfl, fun j => h3 j, h4⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := (h5 g 0 0 (by simp [hg])).1
    exact congrFun this i
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := (h5 0 g 0 (by simp [hg])).2.1
    exact congrFun this i
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx1
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx2
    have hsum : (∑ i, a i • M i) + (∑ i, b i • M' i) = (0 : ZMod 2) • e0 n := by
      rw [ha, hb, zero_smul]
      funext j
      simp [z2_add_self]
    obtain ⟨ha0, -, -⟩ := h5 a b 0 hsum
    rw [← ha, ha0]
    simp

end PankovSolB

open PankovSolB in
theorem solution (k : ℕ) (hk : 3 ≤ k) :
    ∃ S S' : Submodule (ZMod 2) (Fin (2 ^ k - 1) → ZMod 2),
      IsSimplexCode k S ∧ IsSimplexCode k S' ∧ S ⊓ S' = ⊥ := by
  obtain ⟨M, M', h⟩ := main k hk
  obtain ⟨a, b, c⟩ := toSimplex rfl M M' h
  exact ⟨_, _, a, b, c⟩
