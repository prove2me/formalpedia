-- Prove2me | solution 1 for GongMSD.proposition_C_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:56:14.849662+00:00
-- url     : https://prove2.me/submissions/1b379110-ca33-4e5a-9204-79599c40f432

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace GongH9C

variable {s m n : ℕ}

lemma cw_apply (G : Fin m → Fin n → BinField s) (u : Fin m → BinField s) (i : Fin n) :
    codeword G u i = ∑ a, u a * G a i := by
  simp [codeword, Finset.sum_apply]

lemma cw_add (G : Fin m → Fin n → BinField s) (u v : Fin m → BinField s) :
    codeword G (u + v) = codeword G u + codeword G v := by
  simp [codeword, add_smul, Finset.sum_add_distrib]

lemma cw_sub (G : Fin m → Fin n → BinField s) (u v : Fin m → BinField s) :
    codeword G (u - v) = codeword G u - codeword G v := by
  simp [codeword, sub_smul, Finset.sum_sub_distrib]

lemma cw_smul (G : Fin m → Fin n → BinField s) (c : BinField s) (u : Fin m → BinField s) :
    codeword G (c • u) = c • codeword G u := by
  simp [codeword, Finset.smul_sum, mul_smul]

lemma cw_single (G : Fin m → Fin n → BinField s) (a : Fin m) :
    codeword G (Pi.single a 1) = G a := by
  unfold codeword
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma cw_inj (G : Fin m → Fin n → BinField s) (hG : LinearIndependent (BinField s) G)
    {u v : Fin m → BinField s} (h : codeword G u = codeword G v) : u = v := by
  rw [Fintype.linearIndependent_iff] at hG
  have h0 : codeword G (u - v) = 0 := by rw [cw_sub, h, sub_self]
  have := hG (u - v) h0
  funext a
  have := this a
  simpa [sub_eq_zero] using this

lemma mem_stab (G : Fin m → Fin n → BinField s) (k : ℕ) (w : Fin n → BinField s) :
    w ∈ stabSpace G k ↔ ∃ c : Fin m → BinField s, (∀ a, a.val < k → c a = 0) ∧ codeword G c = w := by
  constructor
  · intro hw
    unfold stabSpace at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨Pi.single a 1, ?_, cw_single G a⟩
      intro b hb
      have : b ≠ a := by rintro rfl; omega
      simp [this]
    | zero => exact ⟨0, by simp, by simp [codeword]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨c', hc', rfl⟩ := hy
      exact ⟨c + c', fun a ha => by simp [hc a ha, hc' a ha], cw_add G c c'⟩
    | smul t x _ hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨t • c, fun a ha => by simp [hc a ha], cw_smul G t c⟩
  · rintro ⟨c, hc, rfl⟩
    unfold codeword
    apply Submodule.sum_mem
    intro a _
    by_cases ha : a.val < k
    · rw [hc a ha, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by omega, rfl⟩)

lemma lw_eq (G : Fin m → Fin n → BinField s) (k : ℕ) (u : Fin m → BinField s)
    (hu : ∀ a : Fin m, k ≤ a.val → u a = 0) : logicalWord G k u = codeword G u := by
  unfold logicalWord codeword
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with h
  · rfl
  · rw [hu a (by omega), zero_smul]

lemma prod_diag {U : Type*} [Fintype U] [DecidableEq U] : ∀ (n : ℕ) (f : Fin n → U → ℂ),
    (List.ofFn fun i => Matrix.diagonal (f i)).prod = Matrix.diagonal (fun u => ∏ i, f i u) := by
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => f i.succ), Matrix.diagonal_mul_diagonal]
    congr 1
    funext u
    rw [Fin.prod_univ_succ]

end GongH9C

open GongH9C

theorem solution (s : ℕ) {m n : ℕ} (G : Fin m → Fin n → BinField s) (k : ℕ)
    (hG : IsXGenerator G k) (β : BinField s) (e : Fin n → BinField s) :
    let col : Fin n → Fin m → BinField s := fun i a => G a i
    encodeIso G * (List.ofFn fun i => zCol (e i) (col i) * u7Col β (col i)).prod =
        transversalDiag (fun i γ => sgn (tr (e i * γ)) * sgn (tr (β * γ ^ 7))) * encodeIso G ∧
      encodeIso G *ᵥ (fun _ => (1 : ℂ)) =
        (∑ u : Fin m → BinField s, if (∀ a : Fin m, k ≤ a.val → u a = 0) then codeState G k u else 0) ∧
      ∀ a : Fin m, k ≤ a.val →
        (encodeIso G)ᴴ * quditX (G a) * encodeIso G = quditX (Pi.single a 1) := by
  intro col
  have hLI := hG.2.2
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (fun i => zCol (e i) (col i) * u7Col β (col i)) = fun i =>
        Matrix.diagonal (fun u : Fin m → BinField s =>
          sgn (tr (e i * ∑ a, col i a * u a)) * sgn (tr (β * (∑ a, col i a * u a) ^ 7))) := by
      funext i
      simp [zCol, u7Col, Matrix.diagonal_mul_diagonal]
    rw [h1, prod_diag]
    ext x u
    unfold transversalDiag
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold encodeIso
    simp only [Matrix.of_apply]
    split_ifs with h
    · subst h
      rw [one_mul, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      have : codeword G u i = ∑ a, col i a * u a := by
        rw [cw_apply]; apply Finset.sum_congr rfl; intro a _; simp only [col]; ring
      rw [this]
    · simp
  · funext x
    classical
    have hL : (encodeIso G *ᵥ (fun _ => (1 : ℂ))) x =
        if x ∈ rowSpace G then 1 else 0 := by
      simp only [Matrix.mulVec, dotProduct, encodeIso, Matrix.of_apply, mul_one]
      split_ifs with hx
      · unfold rowSpace at hx
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        obtain ⟨u0, rfl⟩ := hx
        rw [Finset.sum_eq_single u0]
        · have : (∑ a, u0 a • G a) = codeword G u0 := rfl
          simp [this]
        · intro u _ hu
          rw [if_neg]
          intro h
          exact hu (cw_inj G hLI (by rw [← h]; rfl))
        · simp
      · apply Finset.sum_eq_zero
        intro u _
        rw [if_neg]
        rintro rfl
        apply hx
        unfold rowSpace
        rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨u, rfl⟩
    rw [hL]
    rw [Finset.sum_apply]
    have hterm : ∀ u : Fin m → BinField s,
        (if (∀ a : Fin m, k ≤ a.val → u a = 0) then codeState G k u else 0) x =
          if (∀ a : Fin m, k ≤ a.val → u a = 0) ∧ x - logicalWord G k u ∈ stabSpace G k
          then (1 : ℂ) else 0 := by
      intro u
      by_cases hc : ∀ a : Fin m, k ≤ a.val → u a = 0
      · rw [if_pos hc]
        unfold codeState
        by_cases hm : x - logicalWord G k u ∈ stabSpace G k
        · rw [if_pos hm, if_pos ⟨hc, hm⟩]
        · rw [if_neg hm, if_neg (fun h => hm h.2)]
      · rw [if_neg hc, if_neg (fun h => hc h.1)]; rfl
    simp only [hterm]
    split_ifs with hx
    · unfold rowSpace at hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨u0, hu0⟩ := hx
      have hx0 : x = codeword G u0 := hu0.symm
      let u1 : Fin m → BinField s := fun a => if a.val < k then u0 a else 0
      rw [Finset.sum_eq_single u1]
      · rw [if_pos]
        refine ⟨fun a ha => by simp only [u1]; rw [if_neg (by omega)], ?_⟩
        rw [lw_eq G k u1 (fun a ha => by simp only [u1]; rw [if_neg (by omega)]), hx0, ← cw_sub,
          mem_stab]
        refine ⟨u0 - u1, ?_, rfl⟩
        intro a ha
        simp [u1, ha]
      · intro u _ hu
        rw [if_neg]
        rintro ⟨hc, hmem⟩
        apply hu
        rw [lw_eq G k u hc, mem_stab] at hmem
        obtain ⟨c, hc0, hcw⟩ := hmem
        have h2 : codeword G u0 = codeword G (u + c) := by
          rw [cw_add, hcw, ← hx0]; abel
        have h3 := cw_inj G hLI h2
        funext a
        simp only [u1]
        split_ifs with ha
        · rw [h3]; simp [hc0 a ha]
        · exact hc a (by omega)
      · simp
    · symm
      apply Finset.sum_eq_zero
      intro u _
      rw [if_neg]
      rintro ⟨hc, hmem⟩
      apply hx
      rw [lw_eq G k u hc, mem_stab] at hmem
      obtain ⟨c, hc0, hcw⟩ := hmem
      have h2 : x = codeword G (u + c) := by
        rw [cw_add, hcw]; abel
      unfold rowSpace
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨u + c, h2.symm⟩
  · intro a _
    ext u u'
    have hE : ∀ (x : Fin n → BinField s) (v : Fin m → BinField s),
        encodeIso G x v = if x = codeword G v then 1 else 0 := fun x v => rfl
    have h1 : ∀ y : Fin n → BinField s, ((encodeIso G)ᴴ * quditX (G a)) u y =
        if codeword G u = y + G a then 1 else 0 := by
      intro y
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (codeword G u)]
      · simp [Matrix.conjTranspose_apply, hE, quditX]
      · intro x _ hx
        simp [Matrix.conjTranspose_apply, hE, hx]
      · simp
    rw [Matrix.mul_apply]
    simp only [h1]
    rw [Finset.sum_eq_single (codeword G u')]
    · simp only [hE, if_true, mul_one, quditX, Matrix.of_apply]
      have hiff : codeword G u = codeword G u' + G a ↔ u = u' + Pi.single a 1 := by
        constructor
        · intro h
          apply cw_inj G hLI
          rw [cw_add, cw_single, h]
        · rintro rfl
          rw [cw_add, cw_single]
      simp only [hiff]
    · intro y _ hy
      simp [hE, hy]
    · simp
