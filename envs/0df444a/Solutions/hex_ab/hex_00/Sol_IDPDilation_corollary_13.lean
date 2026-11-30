-- Prove2me | solution 1 for IDPDilation.corollary_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:22.089598+00:00
-- url     : https://prove2.me/submissions/c7edceb3-d53b-4cb5-87c1-a3b67caedae8

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth
import Theorems.hex_6a.hex_d1.Thm_IDPDilation_nfold_idp_block
import Theorems.hex_4d.hex_7e.Thm_IDPDilation_zero_sum_partition
open Matrix
namespace IDPDilation.TDAux
section
variable {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ]
def DecF (A : Matrix ρ τ ℤ) (S : Finset ρ) (B : ℤ) (y : τ → ℤ) : Prop :=
  ∃ (k : ℕ) (g : Fin k → τ → ℤ), (∀ l, (∀ i ∈ S, (A *ᵥ g l) i = 0) ∧
    (∀ j, 0 ≤ g l j * y j ∧ |g l j| ≤ |y j|) ∧ ∑ j, |g l j| ≤ B) ∧ ∑ l, g l = y
theorem decF_of_fintype (A : Matrix ρ τ ℤ) (S : Finset ρ) (B : ℤ) (y : τ → ℤ)
    {ι : Type} [Fintype ι] (g : ι → τ → ℤ)
    (hg : ∀ l, (∀ i ∈ S, (A *ᵥ g l) i = 0) ∧ (∀ j, 0 ≤ g l j * y j ∧ |g l j| ≤ |y j|) ∧
      ∑ j, |g l j| ≤ B)
    (hs : ∑ l, g l = y) : DecF A S B y := by
  classical
  refine ⟨Fintype.card ι, fun l => g ((Fintype.equivFin ι).symm l), fun l => hg _, ?_⟩
  rw [← hs]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm g
theorem decF_mono (A : Matrix ρ τ ℤ) (S : Finset ρ) {B B' : ℤ} (hB : B ≤ B') (y : τ → ℤ)
    (h : DecF A S B y) : DecF A S B' y := by
  obtain ⟨k, g, hg, hs⟩ := h
  exact ⟨k, g, fun l => ⟨(hg l).1, (hg l).2.1, (hg l).2.2.trans hB⟩, hs⟩
theorem decF_empty (A : Matrix ρ τ ℤ) (y : τ → ℤ) : DecF A ∅ 1 y := by
  classical
  refine decF_of_fintype A ∅ 1 y (ι := Σ j : τ, Fin (y j).natAbs)
    (fun p => Pi.single p.1 (Int.sign (y p.1))) (fun p => ⟨by simp, fun j => ?_, ?_⟩) ?_
  · have hne : y p.1 ≠ 0 := by
      intro h; have h1 : (p.2 : ℕ) < (y p.1).natAbs := p.2.isLt
      have h2 : (y p.1).natAbs = 0 := by simp [h]
      omega
    by_cases hj : j = p.1
    · subst hj
      simp only [Pi.single_eq_same]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]
        constructor
        · linarith
        · norm_num; omega
      · rw [Int.sign_eq_one_of_pos h, abs_of_pos h]
        constructor
        · linarith
        · norm_num; omega
    · simp [Pi.single_eq_of_ne hj]
  · rw [Finset.sum_eq_single p.1]
    · simp only [Pi.single_eq_same]
      rcases Int.sign_trichotomy (y p.1) with h | h | h <;> rw [h] <;> norm_num
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  · funext j
    rw [Finset.sum_apply, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, nsmul_eq_mul]
      rw [mul_comm]; exact Int.sign_mul_natAbs (y j)
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
theorem decF_split (A : Matrix ρ τ ℤ) (S T : Finset ρ) (B : ℤ)
    (hST : ∀ i ∈ S, ∀ i' ∈ T, ∀ j, A i j = 0 ∨ A i' j = 0)
    (hS : ∀ y : τ → ℤ, (∀ i ∈ S, (A *ᵥ y) i = 0) → DecF A S B y)
    (hT : ∀ y : τ → ℤ, (∀ i ∈ T, (A *ᵥ y) i = 0) → DecF A T B y)
    (y : τ → ℤ) (hy : ∀ i ∈ S ∪ T, (A *ᵥ y) i = 0) : DecF A (S ∪ T) B y := by
  classical
  let P : τ → Prop := fun j => ∃ i ∈ S, A i j ≠ 0
  let π1 : (τ → ℤ) → τ → ℤ := fun v j => if P j then v j else 0
  let π2 : (τ → ℤ) → τ → ℤ := fun v j => if P j then 0 else v j
  have hoffS : ∀ i ∈ S, ∀ j, ¬ P j → A i j = 0 := by
    intro i hi j hj
    by_contra h; exact hj ⟨i, hi, h⟩
  have hoffT : ∀ i' ∈ T, ∀ j, P j → A i' j = 0 := by
    intro i' hi' j ⟨i, hi, h⟩
    rcases hST i hi i' hi' j with h' | h'
    · exact absurd h' h
    · exact h'
  have ha : ∀ v, ∀ i ∈ S, (A *ᵥ π1 v) i = (A *ᵥ v) i := by
    intro v i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j
    · simp only [π1, if_pos hj]
    · simp only [π1, if_neg hj, hoffS i hi j hj, zero_mul, mul_zero]
  have hb : ∀ v, ∀ i ∈ S, (A *ᵥ π2 v) i = 0 := by
    intro v i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : P j
    · simp only [π2, if_pos hj, mul_zero]
    · simp only [π2, if_neg hj, hoffS i hi j hj, zero_mul]
  have hc : ∀ v, ∀ i ∈ T, (A *ᵥ π1 v) i = 0 := by
    intro v i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : P j
    · simp only [π1, if_pos hj, hoffT i hi j hj, zero_mul]
    · simp only [π1, if_neg hj, mul_zero]
  have hd : ∀ v, ∀ i ∈ T, (A *ᵥ π2 v) i = (A *ᵥ v) i := by
    intro v i hi
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P j
    · simp only [π2, if_pos hj, hoffT i hi j hj, zero_mul, mul_zero]
    · simp only [π2, if_neg hj]
  obtain ⟨k1, g1, hg1, hs1⟩ := hS (π1 y) (fun i hi => by
    rw [ha y i hi]; exact hy i (Finset.mem_union_left _ hi))
  obtain ⟨k2, g2, hg2, hs2⟩ := hT (π2 y) (fun i hi => by
    rw [hd y i hi]; exact hy i (Finset.mem_union_right _ hi))
  refine decF_of_fintype A (S ∪ T) B y (ι := Fin k1 ⊕ Fin k2)
    (Sum.elim (fun l => π1 (g1 l)) (fun l => π2 (g2 l))) (fun p => ?_) ?_
  · rcases p with l | l
    · simp only [Sum.elim_inl]
      refine ⟨fun i hi => ?_, fun j => ?_, ?_⟩
      · rcases Finset.mem_union.1 hi with hi | hi
        · rw [ha _ i hi]; exact (hg1 l).1 i hi
        · exact hc _ i hi
      · by_cases hj : P j
        · have := (hg1 l).2.1 j
          simp only [π1, if_pos hj] at this ⊢
          exact this
        · simp [π1, if_neg hj]
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hg1 l).2.2
        by_cases hj : P j
        · simp only [π1, if_pos hj, le_refl]
        · simp only [π1, if_neg hj, abs_zero]; exact abs_nonneg _
    · simp only [Sum.elim_inr]
      refine ⟨fun i hi => ?_, fun j => ?_, ?_⟩
      · rcases Finset.mem_union.1 hi with hi | hi
        · exact hb _ i hi
        · rw [hd _ i hi]; exact (hg2 l).1 i hi
      · by_cases hj : P j
        · simp [π2, if_pos hj]
        · have := (hg2 l).2.1 j
          simp only [π2, if_neg hj] at this ⊢
          exact this
      · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hg2 l).2.2
        by_cases hj : P j
        · simp only [π2, if_pos hj, abs_zero]; exact abs_nonneg _
        · simp only [π2, if_neg hj, le_refl]
  · funext j
    rw [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e1 := congrFun hs1 j
    have e2 := congrFun hs2 j
    rw [Finset.sum_apply] at e1 e2
    by_cases hj : P j
    · simp only [π1, π2, if_pos hj] at e1 e2 ⊢
      simp [e1]
    · simp only [π1, π2, if_neg hj] at e1 e2 ⊢
      simp [e2]
theorem sub_conformal {ι : Type} [Fintype ι] (a : ι → ℤ) (c : ℤ)
    (ha : ∀ l, 0 ≤ a l * c ∧ |a l| ≤ |c|) (hs : ∑ l, a l = c) (s : Finset ι) :
    0 ≤ (∑ l ∈ s, a l) * c ∧ |∑ l ∈ s, a l| ≤ |c| := by
  classical
  have hsplit := Finset.sum_add_sum_compl s a
  rw [hs] at hsplit
  rcases le_or_gt 0 c with hc | hc
  · have hal : ∀ l, 0 ≤ a l := by
      intro l
      rcases eq_or_lt_of_le hc with h0 | hpos
      · have := (ha l).2
        rw [← h0, abs_zero] at this
        have := abs_nonneg (a l)
        have : a l = 0 := abs_eq_zero.1 (le_antisymm (by assumption) this)
        omega
      · by_contra h; push_neg at h
        have := mul_neg_of_neg_of_pos h hpos
        linarith [(ha l).1]
    have h1 : 0 ≤ ∑ l ∈ s, a l := Finset.sum_nonneg fun l _ => hal l
    have h2 : 0 ≤ ∑ l ∈ sᶜ, a l := Finset.sum_nonneg fun l _ => hal l
    refine ⟨mul_nonneg h1 hc, ?_⟩
    rw [abs_of_nonneg h1, abs_of_nonneg hc]; linarith
  · have hal : ∀ l, a l ≤ 0 := by
      intro l
      by_contra h; push_neg at h
      have := mul_neg_of_pos_of_neg h hc
      linarith [(ha l).1]
    have h1 : ∑ l ∈ s, a l ≤ 0 := Finset.sum_nonpos fun l _ => hal l
    have h2 : ∑ l ∈ sᶜ, a l ≤ 0 := Finset.sum_nonpos fun l _ => hal l
    refine ⟨mul_nonneg_of_nonpos_of_nonpos h1 hc.le, ?_⟩
    rw [abs_of_nonpos h1, abs_of_neg hc]; linarith
theorem decF_remove (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ))
    (S : Finset ρ) (i : ρ) (G : ℕ)
    (hS : ∀ y : τ → ℤ, (∀ i ∈ S, (A *ᵥ y) i = 0) → DecF A S (G : ℤ) y)
    (y : τ → ℤ) (hy : ∀ i' ∈ insert i S, (A *ᵥ y) i' = 0) :
    DecF A (insert i S) (((2 * (Δ * G) + 1) * G : ℕ) : ℤ) y := by
  classical
  obtain ⟨k, g, hg, hs⟩ := hS y (fun i' h => hy i' (Finset.mem_insert_of_mem h))
  let z : Fin k → Fin 1 → ℤ := fun l _ => (A *ᵥ g l) i
  have hz : ∀ l j, |z l j| ≤ ((Δ * G : ℕ) : ℤ) := by
    intro l _
    simp only [z, Matrix.mulVec, dotProduct]
    calc |∑ j, A i j * g l j| ≤ ∑ j, |A i j * g l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (Δ : ℤ) * |g l j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
      _ = (Δ : ℤ) * ∑ j, |g l j| := by rw [Finset.mul_sum]
      _ ≤ (Δ : ℤ) * G := mul_le_mul_of_nonneg_left (hg l).2.2 (by positivity)
      _ = ((Δ * G : ℕ) : ℤ) := by push_cast; ring
  have hmv : ∀ (s : Finset (Fin k)), A *ᵥ (∑ l ∈ s, g l) = ∑ l ∈ s, A *ᵥ g l :=
    fun s => Matrix.mulVec_sum A s g
  have hzs : ∑ l, z l = 0 := by
    funext _
    rw [Finset.sum_apply]
    simp only [z, Pi.zero_apply]
    rw [← Finset.sum_apply, ← hmv, hs]
    exact hy i (Finset.mem_insert_self _ _)
  obtain ⟨c, part, hpart0, hcard⟩ := IDPDilation.zero_sum_partition (Δ * G) z hz hzs
  refine decF_of_fintype A (insert i S) _ y (ι := Fin c)
    (fun m => ∑ l ∈ Finset.univ.filter (fun l => part l = m), g l) (fun m => ?_) ?_
  · refine ⟨fun i' hi' => ?_, fun j => ?_, ?_⟩
    · rw [hmv, Finset.sum_apply]
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      · have := congrFun (hpart0 m) 0
        rw [Finset.sum_apply] at this
        exact this
      · exact Finset.sum_eq_zero fun l _ => (hg l).1 i' hi'
    · have := sub_conformal (fun l => g l j) (y j) (fun l => (hg l).2.1 j)
        (by rw [← Finset.sum_apply, hs]) (Finset.univ.filter (fun l => part l = m))
      rw [Finset.sum_apply]; exact this
    · have hc := hcard m
      simp only [mul_one, pow_one] at hc
      calc ∑ j, |(∑ l ∈ Finset.univ.filter (fun l => part l = m), g l) j|
          ≤ ∑ j, ∑ l ∈ Finset.univ.filter (fun l => part l = m), |g l j| :=
            Finset.sum_le_sum fun j _ => by
              rw [Finset.sum_apply]; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l ∈ Finset.univ.filter (fun l => part l = m), ∑ j, |g l j| := Finset.sum_comm
        _ ≤ ∑ _l ∈ Finset.univ.filter (fun l => part l = m), (G : ℤ) :=
            Finset.sum_le_sum fun l _ => (hg l).2.2
        _ = ((Finset.univ.filter (fun l => part l = m)).card : ℤ) * G := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * (Δ * G) + 1 : ℕ) : ℤ) * G :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = (((2 * (Δ * G) + 1) * G : ℕ) : ℤ) := by push_cast; ring
  · rw [Finset.sum_fiberwise]; exact hs
theorem bound_step (Δ d : ℕ) :
    (2 * (Δ * (2 * Δ + 1) ^ (2 ^ d - 1)) + 1) * (2 * Δ + 1) ^ (2 ^ d - 1) ≤
      (2 * Δ + 1) ^ (2 ^ (d + 1) - 1) := by
  set G := (2 * Δ + 1) ^ (2 ^ d - 1) with hGdef
  have hG : 1 ≤ G := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ^ (d + 1) - 1 = 1 + (2 ^ d - 1) + (2 ^ d - 1) := by
    have := Nat.one_le_two_pow (n := d); rw [pow_succ]; omega
  rw [h2, pow_add, pow_add, pow_one, ← hGdef]
  have : 2 * (Δ * G) + 1 ≤ (2 * Δ + 1) * G := by nlinarith
  calc _ ≤ (2 * Δ + 1) * G * G := Nat.mul_le_mul_right _ this
    _ = _ := by ring
theorem main (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (d : ℕ) (S : Finset ρ)
    (hS : DualTDLe A d S) : ∀ y : τ → ℤ, (∀ i ∈ S, (A *ᵥ y) i = 0) →
      DecF A S (((2 * Δ + 1) ^ (2 ^ d - 1) : ℕ) : ℤ) y := by
  induction hS with
  | empty d =>
    intro y _
    exact decF_mono A ∅ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) y (decF_empty A y)
  | split d S T _ _ _ hST _ _ ihS ihT =>
    intro y hy
    exact decF_split A S T _ hST ihS ihT y hy
  | remove d S i _ _ ih =>
    intro y hy
    exact decF_mono A _ (by exact_mod_cast bound_step Δ d) y (decF_remove A Δ hA S i _ ih y hy)
end
theorem dual_td_graver {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (d : ℕ) (S : Finset ρ)
    (hS : DualTDLe A d S) (y : τ → ℤ) (hy : ∀ i ∈ S, (A *ᵥ y) i = 0) :
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, (∀ i ∈ S, (A *ᵥ g) i = 0) ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧
        ∑ j, |g j| ≤ (((2 * Δ + 1) ^ (2 ^ d - 1) : ℕ) : ℤ)) ∧ gs.sum = y := by
  obtain ⟨k, g, hg, hs⟩ := main A Δ hA d S hS y hy
  refine ⟨List.ofFn g, fun g' hg' => ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hg'
    exact hg l
  · rw [List.sum_ofFn]; exact hs
end IDPDilation.TDAux
open Matrix
open scoped Pointwise
namespace IDPDilation.TDAux.C13
open FourBlockIP.FPT
def IDPInt {σ τ : Type*} [Fintype τ] (D : Matrix σ τ ℤ) (N : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (b : σ → ℤ) (x : τ → ℤ), 0 ≤ x → D *ᵥ x = ((k * N : ℕ) : ℤ) • b →
    ∃ xs : Fin k → τ → ℤ, (∀ i, 0 ≤ xs i ∧ D *ᵥ xs i = (N : ℤ) • b) ∧ ∑ i, xs i = x
def rowR {ρ τ : Type} (A : Matrix ρ τ ℤ) (S : Finset ρ) : Matrix S τ ℤ :=
  A.submatrix Subtype.val id
theorem rowR_mulVec {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (S : Finset ρ) (y : τ → ℤ)
    (s : S) : (rowR A S *ᵥ y) s = (A *ᵥ y) s.1 := rfl
def Uc (Δ d : ℕ) : ℕ := (2 * max Δ 1 + 1) ^ (2 ^ d - 1)
def Kc (U : ℕ) : ℕ :=
  (2 * (4 * 1 + 1) * U + 1) ^ 1 * (Finset.Icc 1 ((2 * (4 * 1 + 1) * U + 1) ^ 1)).lcm id
def fC (Δ : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => Kc (Uc Δ (d + 1)) * fC Δ d
theorem lcm_pos (K : ℕ) : 0 < (Finset.Icc 1 K).lcm id := by
  apply Nat.pos_of_ne_zero
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp
theorem Kc_pos (U : ℕ) : 0 < Kc U := by
  unfold Kc; exact Nat.mul_pos (by positivity) (lcm_pos _)
theorem fC_pos (Δ : ℕ) : ∀ d, 0 < fC Δ d
  | 0 => one_pos
  | d + 1 => Nat.mul_pos (Kc_pos _) (fC_pos Δ d)
theorem idp_empty {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (N : ℕ) :
    IDPInt (rowR A ∅) N := by
  intro k hk b x hx _
  refine ⟨fun l => if l.val = 0 then x else 0, fun l => ⟨?_, ?_⟩, ?_⟩
  · dsimp only; split_ifs
    · exact hx
    · exact le_rfl
  · funext s; exact absurd s.2 (Finset.notMem_empty _)
  · rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp
    · intro l _ hl
      rw [if_neg]; intro h; exact hl (Fin.ext h)
    · simp
theorem idp_split {ρ τ : Type} [Fintype τ] [DecidableEq ρ] (A : Matrix ρ τ ℤ) (N : ℕ)
    (S T : Finset ρ) (hsep : ∀ i ∈ S, ∀ i' ∈ T, ∀ j, A i j = 0 ∨ A i' j = 0)
    (hS : IDPInt (rowR A S) N) (hT : IDPInt (rowR A T) N) : IDPInt (rowR A (S ∪ T)) N := by
  classical
  intro k hk b x hx hAx
  let C : τ → Prop := fun j => ∃ s ∈ S, A s j ≠ 0
  have hSzero : ∀ s ∈ S, ∀ j, ¬ C j → A s j = 0 := fun s hs j hj => by
    by_contra h; exact hj ⟨s, hs, h⟩
  have hTzero : ∀ t ∈ T, ∀ j, C j → A t j = 0 := by
    rintro t ht j ⟨s, hs, hsj⟩
    rcases hsep s hs t ht j with h | h
    · exact absurd h hsj
    · exact h
  let pS : (τ → ℤ) → τ → ℤ := fun y j => if C j then y j else 0
  let pT : (τ → ℤ) → τ → ℤ := fun y j => if C j then 0 else y j
  have hrowS : ∀ s ∈ S, ∀ y, (A *ᵥ pS y) s = (A *ᵥ y) s := by
    intro s hs y; simp only [mulVec, dotProduct]; apply Finset.sum_congr rfl; intro j _
    by_cases h : C j
    · simp [pS, h]
    · simp [pS, h, hSzero s hs j h]
  have hrowS0 : ∀ s ∈ S, ∀ y, (A *ᵥ pT y) s = 0 := by
    intro s hs y; simp only [mulVec, dotProduct]; apply Finset.sum_eq_zero; intro j _
    by_cases h : C j
    · simp [pT, h]
    · simp [pT, h, hSzero s hs j h]
  have hrowT : ∀ t ∈ T, ∀ y, (A *ᵥ pT y) t = (A *ᵥ y) t := by
    intro t ht y; simp only [mulVec, dotProduct]; apply Finset.sum_congr rfl; intro j _
    by_cases h : C j
    · simp [pT, h, hTzero t ht j h]
    · simp [pT, h]
  have hrowT0 : ∀ t ∈ T, ∀ y, (A *ᵥ pS y) t = 0 := by
    intro t ht y; simp only [mulVec, dotProduct]; apply Finset.sum_eq_zero; intro j _
    by_cases h : C j
    · simp [pS, h, hTzero t ht j h]
    · simp [pS, h]
  have hbig : ∀ u : (S ∪ T : Finset ρ), (A *ᵥ x) u.1 = ((k * N : ℕ) : ℤ) * b u := by
    intro u; have := congrFun hAx u; rw [rowR_mulVec] at this; simpa using this
  have pS0 : ∀ y, 0 ≤ y → 0 ≤ pS y := fun y hy j => by
    simp only [pS]; split_ifs
    · exact hy j
    · exact le_rfl
  have pT0 : ∀ y, 0 ≤ y → 0 ≤ pT y := fun y hy j => by
    simp only [pT]; split_ifs
    · exact le_rfl
    · exact hy j
  obtain ⟨xsS, hxsS, hsumS⟩ := hS k hk (fun s => b ⟨s.1, Finset.mem_union_left _ s.2⟩) (pS x)
    (pS0 x hx) (by
      funext s; rw [rowR_mulVec, hrowS s.1 s.2, hbig ⟨s.1, Finset.mem_union_left _ s.2⟩]; simp)
  obtain ⟨xsT, hxsT, hsumT⟩ := hT k hk (fun s => b ⟨s.1, Finset.mem_union_right _ s.2⟩) (pT x)
    (pT0 x hx) (by
      funext s; rw [rowR_mulVec, hrowT s.1 s.2, hbig ⟨s.1, Finset.mem_union_right _ s.2⟩]; simp)
  refine ⟨fun l => pS (xsS l) + pT (xsT l), fun l => ⟨?_, ?_⟩, ?_⟩
  · exact add_nonneg (pS0 _ (hxsS l).1) (pT0 _ (hxsT l).1)
  · funext u
    rw [rowR_mulVec, mulVec_add, Pi.add_apply]
    rcases Finset.mem_union.1 u.2 with hu | hu
    · rw [hrowS _ hu, hrowS0 _ hu, add_zero]
      have := congrFun (hxsS l).2 ⟨u.1, hu⟩
      rw [rowR_mulVec] at this
      rw [this]; simp
    · rw [hrowT _ hu, hrowT0 _ hu, zero_add]
      have := congrFun (hxsT l).2 ⟨u.1, hu⟩
      rw [rowR_mulVec] at this
      rw [this]; simp
  · funext j
    have h1 := congrFun hsumS j
    have h2 := congrFun hsumT j
    simp only [Finset.sum_apply] at h1 h2
    simp only [Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib]
    by_cases h : C j
    · simp only [pS, pT, h, if_true] at h1 h2 ⊢
      simp [h1]
    · simp only [pS, pT, h, if_false] at h1 h2 ⊢
      simp [h2]
def aug {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) (i : ρ) : Matrix ρ (τ ⊕ Fin 1) ℤ :=
  fun r c => Sum.elim (A r) (fun _ => if r = i then 1 else 0) c
theorem transfer {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) (i : ρ) {d : ℕ} {S : Finset ρ}
    (h : DualTDLe A d S) : i ∉ S → DualTDLe (aug A i) d S := by
  induction h with
  | empty d => intro _; exact DualTDLe.empty d
  | split d S T hd hS hT hsep _ _ ihS ihT =>
    intro hi
    rw [Finset.mem_union, not_or] at hi
    refine DualTDLe.split d S T hd hS hT ?_ (ihS hi.1) (ihT hi.2)
    intro a ha a' ha' j
    rcases j with j | u
    · exact hsep a ha a' ha' j
    · left
      simp only [aug, Sum.elim_inr]
      rw [if_neg]; rintro rfl; exact hi.1 ha
  | remove d S i0 hi0 _ ih =>
    intro hi
    rw [Finset.mem_insert, not_or] at hi
    exact DualTDLe.remove d S i0 hi0 (ih hi.2)
theorem aug_bound {ρ τ : Type} [DecidableEq ρ] (A : Matrix ρ τ ℤ) (i : ρ) (Δ : ℕ)
    (hA : ∀ r j, |A r j| ≤ (Δ : ℤ)) : ∀ r c, |aug A i r c| ≤ ((max Δ 1 : ℕ) : ℤ) := by
  intro r c
  rcases c with j | u
  · exact (hA r j).trans (by exact_mod_cast le_max_left Δ 1)
  · simp only [aug, Sum.elim_inr]
    split_ifs
    · simp only [abs_one]; exact_mod_cast le_max_right Δ 1
    · simp
theorem list_sum_comp {α β : Type} (f : α → β) (gs : List (β → ℤ)) :
    (gs.map (fun g a => g (f a))).sum = fun a => gs.sum (f a) := by
  induction gs with
  | nil => funext a; simp
  | cons g gs ih => funext a; simp [List.sum_cons, ih]
theorem idp_remove {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ r j, |A r j| ≤ (Δ : ℤ)) (d : ℕ) (S : Finset ρ) (i : ρ)
    (hi : i ∉ S) (hS : DualTDLe A d S) (N : ℕ) (hN : 0 < N) (hIDP : IDPInt (rowR A S) N) :
    IDPInt (rowR A (insert i S)) (Kc (Uc Δ (d + 1)) * N) := by
  classical
  set t := Fintype.card τ
  let e : τ ≃ Fin t := Fintype.equivFin τ
  let se : τ ⊕ Fin 1 ≃ Fin t ⊕ Fin 1 := Equiv.sumCongr e (Equiv.refl _)
  let B : (q : Fin 1) → Matrix (Fin 1) (Fin ((fun _ : Fin 1 => t) q)) ℤ :=
    fun _ _ c => A i (e.symm c)
  let D : (q : Fin 1) → Matrix S (Fin ((fun _ : Fin 1 => t) q)) ℤ :=
    fun _ s c => A s.1 (e.symm c)
  have hBx : ∀ (q0 : Fin 1) (y : τ → ℤ) (q : Fin 1),
      (B q0 *ᵥ (fun c => y (e.symm c))) q = (A *ᵥ y) i := by
    intro q0 y q; simp only [mulVec, dotProduct, B]; rw [← Equiv.sum_comp e]; simp
  have hDx : ∀ (q0 : Fin 1) (y : τ → ℤ) (s : S),
      (D q0 *ᵥ (fun c => y (e.symm c))) s = (A *ᵥ y) s.1 := by
    intro q0 y s; simp only [mulVec, dotProduct, D]; rw [← Equiv.sum_comp e]; simp
  have hD : ∀ (q : Fin 1) (k : ℕ), 0 < k → ∀ (b : S → ℤ) (x : Fin t → ℤ), 0 ≤ x →
      D q *ᵥ x = ((k * N : ℕ) : ℤ) • b →
      ∃ xs : Fin k → Fin t → ℤ, (∀ l, 0 ≤ xs l ∧ D q *ᵥ xs l = (N : ℤ) • b) ∧ ∑ l, xs l = x := by
    intro q k hk b x hx hDq
    have hre : ∀ y : Fin t → ℤ, D q *ᵥ y = rowR A S *ᵥ (fun j => y (e j)) := by
      intro y; funext s
      have := hDx q (fun j => y (e j)) s
      simp only [Equiv.apply_symm_apply] at this
      rw [this]; rfl
    obtain ⟨xs, hxs, hsum⟩ := hIDP k hk b (fun j => x (e j)) (fun j => hx _)
      (by rw [← hre]; exact hDq)
    refine ⟨fun l c => xs l (e.symm c), fun l => ⟨fun c => (hxs l).1 _, ?_⟩, ?_⟩
    · rw [hre]; convert (hxs l).2 using 2; funext j; simp
    · funext c
      have := congrFun hsum (e.symm c)
      simp only [Finset.sum_apply] at this ⊢
      rw [this]; simp
  have hTD : DualTDLe (aug A i) (d + 1) (insert i S) :=
    DualTDLe.remove d S i hi (transfer A i hS hi)
  have hrow : ∀ (q0 : Fin 1) (y : Fin t ⊕ Fin 1 → ℤ),
      (∀ q, (fromBlocks (B q0) (1 : Matrix (Fin 1) (Fin 1) ℤ) (D q0) (0 : Matrix S (Fin 1) ℤ) *ᵥ y)
          (Sum.inl q) = (aug A i *ᵥ (fun c => y (se c))) i) ∧
      (∀ s : S, (fromBlocks (B q0) (1 : Matrix (Fin 1) (Fin 1) ℤ) (D q0) (0 : Matrix S (Fin 1) ℤ) *ᵥ y)
          (Sum.inr s) = (aug A i *ᵥ (fun c => y (se c))) s.1) := by
    intro q0 y
    constructor
    · intro q
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂]
      congr 1
      · rw [← Equiv.sum_comp e]; simp [aug, se, B]
      · simp [aug, se, Matrix.one_apply, Subsingleton.elim q 0]
    · intro s
      have hs : s.1 ≠ i := fun h => hi (h ▸ s.2)
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
      congr 1
      · rw [← Equiv.sum_comp e]; simp [aug, se, D]
      · simp [aug, se, hs]
  have hG : ∀ (q : Fin 1) (y : Fin t ⊕ Fin 1 → ℤ),
      fromBlocks (B q) (1 : Matrix (Fin 1) (Fin 1) ℤ) (D q) (0 : Matrix S (Fin 1) ℤ) *ᵥ y = 0 →
      ∃ gs : List (Fin t ⊕ Fin 1 → ℤ),
        (∀ g ∈ gs, fromBlocks (B q) (1 : Matrix (Fin 1) (Fin 1) ℤ) (D q)
            (0 : Matrix S (Fin 1) ℤ) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ ((Uc Δ (d + 1) : ℕ) : ℤ)) ∧
        gs.sum = y := by
    intro q y hy
    have hy' : ∀ r ∈ insert i S, (aug A i *ᵥ fun c => y (se c)) r = 0 := by
      intro r hr
      rcases Finset.mem_insert.1 hr with h | h
      · subst h; rw [← (hrow q y).1 0, hy]; rfl
      · rw [show r = (⟨r, h⟩ : S).1 from rfl, ← (hrow q y).2 ⟨r, h⟩, hy]; rfl
    obtain ⟨gs, hgs, hsum⟩ := IDPDilation.TDAux.dual_td_graver (aug A i) (max Δ 1)
      (aug_bound A i Δ hA) (d + 1) (insert i S) hTD _ hy'
    refine ⟨gs.map (fun g j => g (se.symm j)), ?_, ?_⟩
    · intro g' hg'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
      obtain ⟨hgk, hgc, hgb⟩ := hgs g hg
      have hcomp : (fun c => (fun j => g (se.symm j)) (se c)) = g := by funext c; simp
      refine ⟨?_, fun j => ?_, fun j => ?_⟩
      · funext row
        rcases row with q' | s
        · rw [(hrow q _).1 q', hcomp]; exact hgk i (Finset.mem_insert_self _ _)
        · rw [(hrow q _).2 s, hcomp]; exact hgk s.1 (Finset.mem_insert_of_mem s.2)
      · have := hgc (se.symm j)
        simpa using this
      · have h1 : |g (se.symm j)| ≤ ∑ c, |g c| :=
          Finset.single_le_sum (f := fun c => |g c|) (fun c _ => abs_nonneg _) (Finset.mem_univ _)
        exact h1.trans (by simpa [Uc] using hgb)
    · rw [list_sum_comp, hsum]; funext j; simp
  intro k hk b x hx hAx
  have hi' : i ∈ insert i S := Finset.mem_insert_self _ _
  have hbig : ∀ u : (insert i S : Finset ρ), (A *ᵥ x) u.1 =
      ((k * (Kc (Uc Δ (d + 1)) * N) : ℕ) : ℤ) * b u := by
    intro u; have := congrFun hAx u; rw [rowR_mulVec] at this; simpa using this
  obtain ⟨xs, hxs0, hxsB, hxsD, hxsum⟩ := IDPDilation.nfold_idp_block 1 S N (Uc Δ (d + 1)) hN 1
    (fun _ => t) B D hD hG k hk (fun _ => b ⟨i, hi'⟩)
    (fun _ s => b ⟨s.1, Finset.mem_insert_of_mem s.2⟩) (fun _ c => x (e.symm c)) (fun _ c => hx _)
    (by
      rw [Fin.sum_univ_one]; funext q
      rw [hBx 0 x q, hbig ⟨i, hi'⟩]
      simp only [Kc, Pi.smul_apply, smul_eq_mul])
    (by
      intro q; funext s
      rw [hDx q x s, hbig ⟨s.1, Finset.mem_insert_of_mem s.2⟩]
      simp only [Kc, Pi.smul_apply, smul_eq_mul])
  refine ⟨fun l j => xs l 0 (e j), fun l => ⟨fun j => hxs0 l 0 (e j), ?_⟩, ?_⟩
  · funext u
    rw [rowR_mulVec]
    rcases Finset.mem_insert.1 u.2 with hu | hu
    · have h2 := hBx 0 (fun j => xs l 0 (e j)) 0
      simp only [Equiv.apply_symm_apply] at h2
      have h1 := congrFun (hxsB l) 0
      rw [Fin.sum_univ_one] at h1
      rw [hu, ← h2, h1]
      have : u = ⟨i, hi'⟩ := Subtype.ext hu
      subst this
      simp only [Kc, Pi.smul_apply, smul_eq_mul]
    · have h2 := hDx 0 (fun j => xs l 0 (e j)) ⟨u.1, hu⟩
      simp only [Equiv.apply_symm_apply] at h2
      have h1 := congrFun (hxsD l 0) ⟨u.1, hu⟩
      rw [← h2, h1]
      simp only [Kc, Pi.smul_apply, smul_eq_mul]
  · funext j
    have := congrFun (hxsum 0) (e j)
    simp only [Finset.sum_apply] at this ⊢
    rw [this]; simp
theorem claim {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq ρ] [DecidableEq τ]
    (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ r j, |A r j| ≤ (Δ : ℤ)) {d : ℕ} {S : Finset ρ}
    (h : DualTDLe A d S) : IDPInt (rowR A S) (fC Δ d) := by
  induction h with
  | empty d => exact idp_empty A _
  | split d S T _ _ _ hsep _ _ ihS ihT => exact idp_split A _ S T hsep ihS ihT
  | remove d S i hi hS ih => exact idp_remove A Δ hA d S i hi hS (fC Δ d) (fC_pos Δ d) ih
theorem idp_of_univ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (N : ℕ)
    (h : IDPInt (rowR A Finset.univ) N) : IDPInt A N := by
  intro k hk b x hx hAx
  obtain ⟨xs, hxs, hsum⟩ := h k hk (fun s => b s.1) x hx (by
    funext s; rw [rowR_mulVec]; exact congrFun hAx s.1)
  refine ⟨xs, fun l => ⟨(hxs l).1, ?_⟩, hsum⟩
  funext r
  have := congrFun (hxs l).2 ⟨r, Finset.mem_univ r⟩
  rw [rowR_mulVec] at this
  exact this
theorem hasIDP_of_IDPInt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (M : ℕ) (hM : 0 < M)
    (h : IDPInt A M) (b : Fin m → ℤ) :
    HasIDP ((M : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
        (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}) := by
  intro k x hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨y, -, hy⟩ := Set.mem_smul_set.1 hx
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    funext j
    have := congrFun hy j
    simp [castVec] at this
    exact_mod_cast this.symm
  · obtain ⟨y, hy, hyx⟩ := Set.mem_smul_set.1 hx
    obtain ⟨z, ⟨hz0, hzA⟩, hzy⟩ := Set.mem_smul_set.1 hy
    have hxz : ∀ j, (x j : ℝ) = (k : ℝ) * ((M : ℝ) * z j) := by
      intro j
      have := congrFun hyx j
      rw [← hzy] at this
      simp [castVec] at this
      linarith
    have hx0 : 0 ≤ x := by
      intro j
      have h1 := hxz j
      have : (0 : ℝ) ≤ (x j : ℝ) := by rw [h1]; have := hz0 j; positivity
      exact_mod_cast this
    have hAx : A *ᵥ x = ((k * M : ℕ) : ℤ) • b := by
      funext i
      have hb := congrFun hzA i
      simp only [castVec] at hb
      have : (((A *ᵥ x) i : ℤ) : ℝ) = ((((k * M : ℕ) : ℤ) • b) i : ℝ) := by
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        push_cast
        simp_rw [hxz]
        rw [← hb, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      exact_mod_cast this
    obtain ⟨xs, hxs, hsum⟩ := h k hk b x hx0 hAx
    refine ⟨xs, fun l => ?_, hsum.symm⟩
    obtain ⟨hl0, hlA⟩ := hxs l
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    refine Set.mem_smul_set.2 ⟨(M : ℝ)⁻¹ • castVec (xs l), ⟨fun j => ?_, ?_⟩, ?_⟩
    · simp only [castVec, Pi.smul_apply, smul_eq_mul]
      have : (0 : ℝ) ≤ (xs l j : ℝ) := by exact_mod_cast hl0 j
      positivity
    · funext i
      have := congrFun hlA i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      have hr : (∑ j, (A i j : ℝ) * (xs l j : ℝ)) = (M : ℝ) * (b i : ℝ) := by
        exact_mod_cast this
      simp only [castVec, Pi.smul_apply, smul_eq_mul]
      calc ∑ j, (A i j : ℝ) * ((M : ℝ)⁻¹ * (xs l j : ℝ))
          = (M : ℝ)⁻¹ * ∑ j, (A i j : ℝ) * (xs l j : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = (b i : ℝ) := by rw [hr]; field_simp
    · rw [smul_smul, mul_inv_cancel₀ hMr, one_smul]
theorem corollary_13 (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      IDPDilation.DualTDLe S.2.2 d Finset.univ} M := by
  refine ⟨fC Δ d, fC_pos Δ d, ?_⟩
  intro m n A hA b
  obtain ⟨hb, htd⟩ := hA
  exact hasIDP_of_IDPInt A _ (fC_pos Δ d) (idp_of_univ A _ (claim A Δ hb htd)) b
end IDPDilation.TDAux.C13
open FourBlockIP.FPT IDPDilation in
theorem solution (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    IDPAfterDilation {S : SizedMatrix | (∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)) ∧
      IDPDilation.DualTDLe S.2.2 d Finset.univ} M :=
  IDPDilation.TDAux.C13.corollary_13 d Δ
