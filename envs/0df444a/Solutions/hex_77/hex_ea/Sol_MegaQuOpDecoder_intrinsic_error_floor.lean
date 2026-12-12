-- Prove2me | solution 1 for MegaQuOpDecoder.intrinsic_error_floor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T07:21:51.216274+00:00
-- url     : https://prove2.me/submissions/e026da90-a588-482b-b312-c59ee099c89b

import Mathlib
import Definitions.hex_3a.hex_6c.Def_MegaQuOpDecoder_DEM

set_option autoImplicit false

open Finset MegaQuOpDecoder

private lemma mulVec_flip {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (M : DEM D E) {j k : E} (hcol : ∀ d, M.check d j = M.check d k) (x : E → ZMod 2) :
    M.check.mulVec (x + Pi.single j 1 + Pi.single k 1) = M.check.mulVec x := by
  funext d
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hj : ∑ e : E, M.check d e * (Pi.single j (1 : ZMod 2) : E → ZMod 2) e = M.check d j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hk : ∑ e : E, M.check d e * (Pi.single k (1 : ZMod 2) : E → ZMod 2) e = M.check d k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hj, hk, hcol d, add_assoc]
  have h2 : M.check d k + M.check d k = 0 := CharTwo.add_self_eq_zero (M.check d k)
  rw [h2, add_zero]

private lemma dotProduct_flip_ne {E : Type*} [Fintype E] [DecidableEq E]
    (L : E → ZMod 2) {j k : E} (hL : L j ≠ L k) (x : E → ZMod 2) :
    dotProduct L (x + Pi.single j 1 + Pi.single k 1) ≠ dotProduct L x := by
  intro heq
  simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib] at heq
  have hj : ∑ e : E, L e * (Pi.single j (1 : ZMod 2) : E → ZMod 2) e = L j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hk : ∑ e : E, L e * (Pi.single k (1 : ZMod 2) : E → ZMod 2) e = L k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hj, hk, add_assoc] at heq
  have hjk0 : L j + L k = 0 := by
    have := add_left_cancel (heq.trans (add_zero _).symm)
    exact this
  have hEq : L j = L k := CharTwo.add_eq_zero.mp hjk0
  exact hL hEq

private lemma configProb_nonneg {E : Type*} [Fintype E] {p : E → ℝ}
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (x : E → ZMod 2) : 0 ≤ configProb p x := by
  unfold configProb
  refine Finset.prod_nonneg (fun e _ => ?_)
  split_ifs
  · exact (hp e).1
  · linarith [(hp e).2]

theorem solution {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E]
    [DecidableEq E] (M : DEM D E) (hM : M.IsValid) (L : E → ZMod 2) (j k : E) (hjk : j ≠ k)
    (hcol : ∀ d, M.check d j = M.check d k) (hL : L j ≠ L k) :
    (∀ (dec : Decoder D) (x : E → ZMod 2),
        dec (M.check.mulVec x) ≠ dotProduct L x ∨
          dec (M.check.mulVec (x + Pi.single j 1 + Pi.single k 1)) ≠
            dotProduct L (x + Pi.single j 1 + Pi.single k 1)) ∧
    (0 < M.prior j → M.prior j < 1 → 0 < M.prior k → M.prior k < 1 →
        ∃ c : ℝ, 0 < c ∧ ∀ dec : Decoder D, c ≤ readoutErrorProb M L dec) := by
  have hpart1 : ∀ (dec : Decoder D) (x : E → ZMod 2),
      dec (M.check.mulVec x) ≠ dotProduct L x ∨
        dec (M.check.mulVec (x + Pi.single j 1 + Pi.single k 1)) ≠
          dotProduct L (x + Pi.single j 1 + Pi.single k 1) := by
    intro dec x
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2⟩
    rw [mulVec_flip M hcol x] at h2
    exact dotProduct_flip_ne L hL x (h2.symm.trans h1)
  refine ⟨hpart1, ?_⟩
  intro hj0 hj1 hk0 hk1
  let x₀ : E → ZMod 2 := fun e =>
    if e = j ∨ e = k then 0 else if M.prior e = 0 then 0 else 1
  let x₁ : E → ZMod 2 := x₀ + Pi.single j 1 + Pi.single k 1
  have hx0_pos : 0 < configProb M.prior x₀ := by
    unfold configProb
    refine Finset.prod_pos (fun e _ => ?_)
    by_cases he : e = j ∨ e = k
    · have hxe : x₀ e = 0 := by simp [x₀, he]
      rw [hxe]; simp only [zero_ne_one, ↓reduceIte]
      rcases he with rfl | rfl <;> linarith
    · by_cases hp0 : M.prior e = 0
      · have hxe : x₀ e = 0 := by simp [x₀, he, hp0]
        rw [hxe, hp0]; norm_num
      · have hxe : x₀ e = 1 := by simp [x₀, he, hp0]
        rw [hxe]; simp only [↓reduceIte]
        exact lt_of_le_of_ne (hM e).1 (Ne.symm hp0)
  have hx1_pos : 0 < configProb M.prior x₁ := by
    unfold configProb
    refine Finset.prod_pos (fun e _ => ?_)
    by_cases hej : e = j
    · subst hej
      have hxe : x₁ e = 1 := by
        simp [x₁, x₀, Pi.single_eq_of_ne hjk]
      rw [hxe]; simp [hj0]
    · by_cases hek : e = k
      · subst hek
        have hxe : x₁ e = 1 := by
          simp [x₁, x₀, Pi.single_eq_of_ne (Ne.symm hjk)]
        rw [hxe]; simp [hk0]
      · have he : ¬(e = j ∨ e = k) := by tauto
        have hxe : x₁ e = x₀ e := by
          simp [x₁, Pi.single_eq_of_ne hej, Pi.single_eq_of_ne hek]
        rw [hxe]
        by_cases hp0 : M.prior e = 0
        · have hx0e : x₀ e = 0 := by simp [x₀, he, hp0]
          rw [hx0e, hp0]; norm_num
        · have hx0e : x₀ e = 1 := by simp [x₀, he, hp0]
          rw [hx0e]; simp only [↓reduceIte]
          exact lt_of_le_of_ne (hM e).1 (Ne.symm hp0)
  refine ⟨min (configProb M.prior x₀) (configProb M.prior x₁), lt_min hx0_pos hx1_pos, ?_⟩
  intro dec
  unfold readoutErrorProb
  rcases hpart1 dec x₀ with h0 | h1
  · calc min (configProb M.prior x₀) (configProb M.prior x₁)
        ≤ configProb M.prior x₀ := min_le_left _ _
      _ ≤ ∑ x ∈ univ.filter (fun x : E → ZMod 2 => dec (M.check.mulVec x) ≠ dotProduct L x),
            configProb M.prior x :=
          Finset.single_le_sum (fun x _ => configProb_nonneg hM x)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
  · calc min (configProb M.prior x₀) (configProb M.prior x₁)
        ≤ configProb M.prior x₁ := min_le_right _ _
      _ ≤ ∑ x ∈ univ.filter (fun x : E → ZMod 2 => dec (M.check.mulVec x) ≠ dotProduct L x),
            configProb M.prior x :=
          Finset.single_le_sum (fun x _ => configProb_nonneg hM x)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
