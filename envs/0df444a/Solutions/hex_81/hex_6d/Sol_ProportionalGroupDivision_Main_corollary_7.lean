-- Prove2me | solution 1 for ProportionalGroupDivision.Main.corollary_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:26:23.001274+00:00
-- url     : https://prove2.me/submissions/f1e88a27-04b3-4a63-9641-c5e424888bae

import Mathlib
import Definitions.hex_2a.hex_b2.Def_ProportionalGroupDivision_Main_Structured
import Definitions.hex_54.hex_ae.Def_ProportionalGroupDivision_Main_Discrepancy

open scoped BigOperators

namespace ProportionalGroupDivision.Main.TreeAux

theorem C_nonneg (C : ℝ) (hC : TopDownBound C) : 0 ≤ C := by
  have hs : IsStructured (fun (_ : Fin 1) (g : Fin 0) => (Fin.elim0 g : ℝ)) (fun _ => (1:ℝ)) :=
    ⟨fun _ => one_pos, fun a b _ => le_refl _, fun _ g => g.elim0, fun _ g => g.elim0⟩
  obtain ⟨x, -, hx⟩ := hC 1 0 (fun _ => 1) (fun _ g => Fin.elim0 g) (fun g => Fin.elim0 g) hs
    (fun g => g.elim0)
  have h := hx 0
  simp only [Finset.univ_eq_empty, Finset.sum_empty, abs_zero] at h
  have h1 : 0 < Real.logb 2 (4 * max 1 (((1:ℕ):ℝ) / 1)) :=
    Real.logb_pos (by norm_num) (by norm_num)
  have h2 : 0 < Real.sqrt (1 * Real.logb 2 (4 * 1 / 1)) :=
    Real.sqrt_pos.mpr (by rw [one_mul]; exact Real.logb_pos (by norm_num) (by norm_num))
  by_contra hneg
  push Not at hneg
  have : C * Real.logb 2 (4 * max 1 (((1:ℕ):ℝ) / 1)) * Real.sqrt (1 * Real.logb 2 (4 * 1 / 1)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg h1) h2
  linarith

theorem group_le {n : ℕ} {γ : Type*} (B : Fin n → γ → ℝ) (δ : Fin n → ℝ)
    (h : IsStructured B δ) (g : γ) (v : ℝ) (hv : 0 < v) :
    ∑ j, (if δ j ≤ v then B j g else 0) ≤ v := by
  classical
  by_cases hex : ∃ j, δ j ≤ v
  · let s := Finset.univ.filter (fun j => δ j ≤ v)
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, by simp [s, hj]⟩
    have hj0 : δ (s.min' hs) ≤ v := (Finset.mem_filter.mp (s.min'_mem hs)).2
    calc ∑ j, (if δ j ≤ v then B j g else 0)
        ≤ ∑ j, (if s.min' hs ≤ j then B j g else 0) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases h1 : δ j ≤ v
          · have : s.min' hs ≤ j := s.min'_le j (by simp [s, h1])
            simp [h1, this]
          · simp only [h1, if_false]
            split_ifs
            · exact (h.2.2.1 j g).1
            · exact le_refl _
      _ = ∑ j ∈ Finset.univ.filter (fun j => s.min' hs ≤ j), B j g := (Finset.sum_filter _ _).symm
      _ ≤ δ (s.min' hs) := h.2.2.2 _ g
      _ ≤ v := hj0
  · push Not at hex
    have : ∑ j, (if δ j ≤ v then B j g else 0) = 0 :=
      Finset.sum_eq_zero (fun j _ => by simp [not_le.mpr (hex j)])
    rw [this]; exact hv.le

theorem cor7_gen (C : ℝ) (hC : TopDownBound C) {ι : Type} [Fintype ι] [DecidableEq ι]
    (nn : ι → ℕ) {γ : Type} [Fintype γ] [DecidableEq γ]
    (A : (i : ι) → Fin (nn i) → γ → ℝ) (Δ : (i : ι) → Fin (nn i) → ℝ)
    (hA : ∀ i, IsStructured (A i) (Δ i)) (D R : ℝ) (hD : 0 < D) (hDΔ : ∀ i j, D ≤ Δ i j)
    (hR : ∀ i j i' j', Δ i j / Δ i' j' ≤ R) (x₀ : γ → ℝ) (hx₀ : ∀ g, x₀ g ∈ Set.Icc (0:ℝ) 1) :
    ∃ x : γ → ℝ, (∀ g, x g = 0 ∨ x g = 1) ∧ ∀ i j,
      |∑ g, A i j g * (x₀ g - x g)| ≤
        C * Real.logb 2 (4 * max 1 ((∑ i, (nn i : ℝ)) / D)) *
          Real.sqrt ((Fintype.card ι : ℝ) * Δ i j * Real.logb 2 (4 * R)) := by
  classical
  have hC0 := C_nonneg C hC
  let P := (Σ i, Fin (nn i))
  let N := Fintype.card P
  let e0 : P ≃ Fin N := Fintype.equivFin P
  let f : Fin N → ℝ := fun l => Δ (e0.symm l).1 (e0.symm l).2
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  let e : Fin N ≃ P := (Fin.revPerm.trans (Tuple.sort f)).trans e0.symm
  have he : ∀ l, e l = e0.symm (Tuple.sort f (Fin.rev l)) := fun l => rfl
  let Δp : P → ℝ := fun p => Δ p.1 p.2
  have hanti : Antitone (fun l => Δp (e l)) := by
    intro l l' hll'
    have := hmono (Fin.rev_le_rev.mpr hll')
    simpa [Δp, he, f] using this
  let eg : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let M := Fintype.card γ
  let A' : Matrix (Fin N) (Fin M) ℝ := fun l c => A (e l).1 (e l).2 (eg.symm c)
  let Δ' : Fin N → ℝ := fun l => (Fintype.card ι : ℝ) * Δp (e l)
  have hcard : ∀ _ : Fin N, (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    intro l
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨(e l).1⟩
    exact_mod_cast this
  have hΔpos : ∀ p : P, 0 < Δp p := fun p => (hA p.1).1 p.2
  have hstruct : IsStructured A' Δ' := by
    refine ⟨fun l => mul_pos (by linarith [hcard l]) (hΔpos _), ?_, ?_, ?_⟩
    · intro l l' hll'
      exact mul_le_mul_of_nonneg_left (hanti hll') (by linarith [hcard l])
    · intro l c
      exact (hA (e l).1).2.2.1 (e l).2 (eg.symm c)
    · intro l c
      set v := Δp (e l)
      let F : P → ℝ := fun p => A p.1 p.2 (eg.symm c)
      have hF : ∀ p, 0 ≤ F p := fun p => ((hA p.1).2.2.1 p.2 _).1
      calc ∑ h ∈ Finset.univ.filter (fun h => l ≤ h), A' h c
          = ∑ h, (if l ≤ h then F (e h) else 0) := by
            rw [Finset.sum_filter]
        _ ≤ ∑ h, (if Δp (e h) ≤ v then F (e h) else 0) := by
            apply Finset.sum_le_sum
            intro h _
            by_cases h1 : l ≤ h
            · simp [h1, hanti h1, v]
            · simp only [h1, if_false]
              split_ifs
              · exact hF _
              · exact le_refl _
        _ = ∑ p, (if Δp p ≤ v then F p else 0) :=
            Equiv.sum_comp e (fun p => if Δp p ≤ v then F p else 0)
        _ = ∑ i, ∑ j, (if Δ i j ≤ v then A i j (eg.symm c) else 0) := by
            rw [Fintype.sum_sigma]
        _ ≤ ∑ _i : ι, v := Finset.sum_le_sum (fun i _ =>
            group_le (A i) (Δ i) (hA i) (eg.symm c) v (hΔpos _))
        _ = Δ' l := by simp [Δ', v]
  obtain ⟨x', hx'01, hx'⟩ := hC N M Δ' A' (fun c => x₀ (eg.symm c)) hstruct (fun c => hx₀ _)
  refine ⟨fun g => x' (eg g), fun g => hx'01 _, ?_⟩
  intro i j
  set l := e.symm ⟨i, j⟩ with hldef
  have hl : e l = ⟨i, j⟩ := e.apply_symm_apply _
  have key := hx' l
  have hsum : ∑ c, A' l c * ((fun c => x₀ (eg.symm c)) c - x' c) =
      ∑ g, A i j g * (x₀ g - x' (eg g)) := by
    rw [← Equiv.sum_comp eg]
    have hgen : ∀ p : P, p = ⟨i, j⟩ → ∑ g, A p.1 p.2 g * (x₀ g - x' (eg g)) =
        ∑ g, A i j g * (x₀ g - x' (eg g)) := by
      rintro p rfl; rfl
    simpa [A'] using hgen (e l) hl
  rw [hsum] at key
  refine le_trans key ?_
  have hN : ((N : ℕ) : ℝ) = ∑ i, (nn i : ℝ) := by
    simp [N, P, Fintype.card_sigma]
  have hl0 : 0 < N := Fin.pos l
  set lN : Fin N := ⟨N - 1, by omega⟩
  set l0 : Fin N := ⟨0, by omega⟩
  have hlast : D ≤ Δ' lN := by
    have h1 := hcard l
    have h2 : D ≤ Δp (e lN) := hDΔ _ _
    calc D = 1 * D := by ring
      _ ≤ (Fintype.card ι : ℝ) * Δp (e lN) :=
          mul_le_mul h1 h2 hD.le (by linarith)
  have hΔ'l : Δ' l = (Fintype.card ι : ℝ) * Δ i j := by
    show (Fintype.card ι : ℝ) * Δp (e l) = _
    rw [hl]
  have hL1 : Real.logb 2 (4 * max 1 (((N:ℕ):ℝ) / Δ' lN)) ≤
      Real.logb 2 (4 * max 1 ((∑ i, (nn i : ℝ)) / D)) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply max_le_max (le_refl _)
    rw [hN]
    apply div_le_div_of_nonneg_left (Finset.sum_nonneg (fun i _ => by positivity)) hD hlast
  have hL1pos : 0 ≤ Real.logb 2 (4 * max 1 (((N:ℕ):ℝ) / Δ' lN)) :=
    (Real.logb_pos (by norm_num) (by
      have := le_max_left 1 (((N:ℕ):ℝ) / Δ' lN); linarith)).le
  have hratio : 4 * Δ' l0 / Δ' lN ≤ 4 * R := by
    have hc : (0:ℝ) < Fintype.card ι := by linarith [hcard l]
    have : 4 * Δ' l0 / Δ' lN = 4 * (Δp (e l0) / Δp (e lN)) := by
      simp only [Δ']
      field_simp
    rw [this]
    have := hR (e l0).1 (e l0).2 (e lN).1 (e lN).2
    linarith
  have hrpos : 0 < 4 * Δ' l0 / Δ' lN := by
    have := hstruct.1 l0; have := hstruct.1 lN; positivity
  have hL2 : Real.logb 2 (4 * Δ' l0 / Δ' lN) ≤ Real.logb 2 (4 * R) :=
    Real.logb_le_logb_of_le (by norm_num) hrpos hratio
  have hsq : Real.sqrt (Δ' l * Real.logb 2 (4 * Δ' l0 / Δ' lN)) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * Δ i j * Real.logb 2 (4 * R)) := by
    apply Real.sqrt_le_sqrt
    rw [← hΔ'l]
    exact mul_le_mul_of_nonneg_left hL2 (hstruct.1 l).le
  calc C * Real.logb 2 (4 * max 1 (((N:ℕ):ℝ) / Δ' lN)) *
        Real.sqrt (Δ' l * Real.logb 2 (4 * Δ' l0 / Δ' lN))
      ≤ C * Real.logb 2 (4 * max 1 ((∑ i, (nn i : ℝ)) / D)) *
          Real.sqrt ((Fintype.card ι : ℝ) * Δ i j * Real.logb 2 (4 * R)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hL1 hC0) hsq (Real.sqrt_nonneg _)
        exact mul_nonneg hC0 (le_trans hL1pos hL1)

end ProportionalGroupDivision.Main.TreeAux

open ProportionalGroupDivision.Main ProportionalGroupDivision.Main.TreeAux

theorem solution (C : ℝ) (hC : TopDownBound C) (k m : ℕ) (hk : 0 < k) (hm : 0 < m)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (A : GroupMatrices n m)
    (Δ : (i : Fin k) → Fin (n i) → ℝ) (hA : ∀ i, IsStructured (A i) (Δ i)) (r d : ℝ)
    (hr : IsGreatest {q : ℝ | ∃ (i : Fin k) (j : Fin (n i)) (i' : Fin k) (j' : Fin (n i')),
      q = Δ i j / Δ i' j'} r)
    (hd : IsLeast {q : ℝ | ∃ (i : Fin k) (j : Fin (n i)), q = Δ i j} d)
    (x₀ : Fin m → ℝ) (hx₀ : ∀ g, x₀ g ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : Fin m → ℝ, (∀ g, x g = 0 ∨ x g = 1) ∧
      ∀ (i : Fin k) (j : Fin (n i)),
        |∑ g, A i j g * (x₀ g - x g)| ≤
          Xi C (max 1 ((∑ i, (n i : ℝ)) / d)) r * Real.sqrt ((k : ℝ) * Δ i j) := by
  obtain ⟨⟨i0, j0, hd0⟩, hdlow⟩ := hd
  have hdpos : 0 < d := hd0 ▸ (hA i0).1 j0
  obtain ⟨x, h01, hx⟩ := cor7_gen C hC n A Δ hA d r hdpos (fun i j => hdlow ⟨i, j, rfl⟩)
    (fun i j i' j' => hr.2 ⟨i, j, i', j', rfl⟩) x₀ hx₀
  refine ⟨x, h01, fun i j => le_trans (hx i j) (le_of_eq ?_)⟩
  have hkΔ : (0:ℝ) ≤ (k:ℝ) * Δ i j := mul_nonneg (Nat.cast_nonneg _) ((hA i).1 j).le
  simp only [Xi, Fintype.card_fin]
  rw [Real.sqrt_mul hkΔ]
  ring
