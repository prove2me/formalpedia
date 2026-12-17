-- Prove2me | solution 1 for QSpeedupDepth.claim_7_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:14:59.874505+00:00
-- url     : https://prove2.me/submissions/2bf1008f-1ec1-4df6-b498-0e27fd3bab89

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances

set_option autoImplicit false

open QSpeedupDepth

/-- `Pr_{S ∼ D}[P S]` written as a sum over all sets with an indicator. -/
private lemma prS_eq_sum_ite {N : ℕ} (D : SetDist N) (P : Finset (Fin N) → Prop)
    [DecidablePred P] : prS D P = ∑ S, if P S then D S else 0 := by
  classical
  unfold prS
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases h : P S <;> simp [h]

private lemma prS_nonneg {N : ℕ} (D : SetDist N) (hD : IsSetDist D)
    (P : Finset (Fin N) → Prop) : 0 ≤ prS D P := by
  classical
  unfold prS
  exact Finset.sum_nonneg (fun S _ => hD.1 S)

/-- `Σ_i Pr[i ∈ S] = Σ_S |S| D(S)`. -/
private lemma sum_weights {N : ℕ} (D : SetDist N) (T : Finset (Fin N)) :
    ∑ i ∈ T, prS D (fun S => i ∈ S) = ∑ S, ((S ∩ T).card : ℝ) * D S := by
  classical
  simp_rw [prS_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  have hfil : T.filter (fun i => i ∈ S) = S ∩ T := by
    ext i; simp [and_comm]
  rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul]

/-- The union bound `dist_D(x, y) ≤ dist_W(x, y)` with `W_i = Pr[i ∈ S]`. -/
private lemma distD_le_distW {N : ℕ} (D : SetDist N) (hD : IsSetDist D) (x y : Cube N) :
    distD D x y ≤ distW (fun i => prS D (fun S => i ∈ S)) x y := by
  classical
  unfold distD distW
  rw [sum_weights, prS_eq_sum_ite]
  refine Finset.sum_le_sum (fun S _ => ?_)
  by_cases h : (S ∩ delta x y).Nonempty
  · rw [if_pos h]
    have h1 : (1 : ℝ) ≤ ((S ∩ delta x y).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr h
    nlinarith [hD.1 S]
  · rw [if_neg h]
    exact mul_nonneg (Nat.cast_nonneg _) (hD.1 S)

private lemma sum_weights_le {N t : ℕ} (D : SetDist N) (hD : IsSetDist D)
    (hsupp : SupportedLE D t) :
    ∑ i, prS D (fun S => i ∈ S) ≤ (t : ℝ) := by
  classical
  rw [sum_weights]
  calc ∑ S, ((S ∩ Finset.univ).card : ℝ) * D S ≤ ∑ S, (t : ℝ) * D S := by
        refine Finset.sum_le_sum (fun S _ => ?_)
        rw [Finset.inter_univ]
        by_cases h : t < S.card
        · rw [hsupp S h]; simp
        · push_neg at h
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hD.1 S)
    _ = (t : ℝ) := by rw [← Finset.mul_sum, hD.2, mul_one]

private lemma distW_nonneg {N : ℕ} (W : Fin N → ℝ) (hW : ∀ i, 0 ≤ W i) (x y : Cube N) :
    0 ≤ distW W x y :=
  Finset.sum_nonneg (fun i _ => hW i)

private lemma distW_le_sum {N : ℕ} (W : Fin N → ℝ) (hW : ∀ i, 0 ≤ W i) (x y : Cube N) :
    distW W x y ≤ ∑ i, W i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hW i)

/-- The infimum over the finite nonempty set `A` is attained. -/
private lemma exists_min_distW {N : ℕ} (W : Fin N → ℝ) (x : Cube N) (A : Set (Cube N))
    (hA : A.Nonempty) :
    ∃ y ∈ A, distWSet W x A = distW W x y ∧ ∀ z ∈ A, distW W x y ≤ distW W x z := by
  obtain ⟨y, hyA, hy⟩ := Set.exists_min_image A (fun z => distW W x z) (Set.toFinite A) hA
  refine ⟨y, hyA, ?_, hy⟩
  unfold distWSet
  apply IsLeast.csInf_eq
  refine ⟨⟨y, hyA, rfl⟩, ?_⟩
  rintro r ⟨z, hz, rfl⟩
  exact hy z hz

private lemma dTal_bddAbove {N : ℕ} (x : Cube N) (A : Set (Cube N)) (hA : A.Nonempty) :
    BddAbove {s | ∃ W : Fin N → ℝ, (∀ i, 0 ≤ W i) ∧ ∑ i, W i ^ 2 ≤ 1 ∧ s = distWSet W x A} := by
  refine ⟨(N : ℝ), ?_⟩
  rintro s ⟨W, hW0, hW1, rfl⟩
  obtain ⟨y, _, hy, _⟩ := exists_min_distW W x A hA
  rw [hy]
  refine (distW_le_sum W hW0 x y).trans ?_
  have hle : ∀ i, W i ≤ 1 := by
    intro i
    have hi : W i ^ 2 ≤ ∑ j, W j ^ 2 :=
      Finset.single_le_sum (f := fun j => W j ^ 2) (fun j _ => sq_nonneg (W j))
        (Finset.mem_univ i)
    nlinarith [hW0 i]
  calc ∑ i, W i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hle i)
    _ = (N : ℝ) := by simp

theorem solution : ∀ (N t : ℕ), 1 ≤ N → ∀ D : SetDist N, IsSetDist D → SupportedLE D t →
    ∀ (x : Cube N) (A : Set (Cube N)), A.Nonempty →
      ∃ i : Fin N, distDSet D x A ^ 2 / (t * dTal x A ^ 2) ≤ prS D (fun S => i ∈ S) := by
  intro N t hN D hD hsupp x A hA
  classical
  set W : Fin N → ℝ := fun i => prS D (fun S => i ∈ S) with hWdef
  have hW0 : ∀ i, 0 ≤ W i := fun i => prS_nonneg D hD _
  -- a heaviest coordinate
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  refine ⟨i0, ?_⟩
  -- the minimiser of `dist_W(x, ·)` over `A`
  obtain ⟨y, hyA, hyset, hymin⟩ := exists_min_distW W x A hA
  -- `0 ≤ dist_D(x, A) ≤ dist_W(x, y)`
  have hDnonneg : ∀ z, 0 ≤ distD D x z := fun z => prS_nonneg D hD _
  have hdistD_nonneg : 0 ≤ distDSet D x A := by
    unfold distDSet
    apply le_csInf (hA.image _)
    rintro r ⟨z, _, rfl⟩
    exact hDnonneg z
  have hdistD_le : distDSet D x A ≤ distW W x y := by
    unfold distDSet
    have hbdd : BddBelow ((fun z => distD D x z) '' A) := by
      refine ⟨0, ?_⟩
      rintro r ⟨z, _, rfl⟩
      exact hDnonneg z
    exact (csInf_le hbdd ⟨y, hyA, rfl⟩).trans (distD_le_distW D hD x y)
  -- `dist_W(x, y) ≤ ‖W‖₂ · d_Tal(x, A)`
  set s : ℝ := Real.sqrt (∑ i, W i ^ 2) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = ∑ i, W i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (W i)))
  have hWTal : distW W x y ≤ s * dTal x A := by
    rcases hs0.lt_or_eq with hspos | hszero
    · -- normalise `W`
      set W' : Fin N → ℝ := fun i => W i / s with hW'def
      have hW'0 : ∀ i, 0 ≤ W' i := fun i => div_nonneg (hW0 i) hs0
      have hW'1 : ∑ i, W' i ^ 2 ≤ 1 := by
        have : ∑ i, W' i ^ 2 = (∑ i, W i ^ 2) / s ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [hW'def, div_pow]
        rw [this, ← hsq, div_self (by positivity)]
      have hmem : distWSet W' x A ∈
          {s | ∃ W : Fin N → ℝ, (∀ i, 0 ≤ W i) ∧ ∑ i, W i ^ 2 ≤ 1 ∧ s = distWSet W x A} :=
        ⟨W', hW'0, hW'1, rfl⟩
      have hle1 : distWSet W' x A ≤ dTal x A := le_csSup (dTal_bddAbove x A hA) hmem
      have hscale : ∀ z, distW W' x z = distW W x z / s := by
        intro z
        unfold distW
        rw [Finset.sum_div]
      have hle2 : distW W x y / s ≤ distWSet W' x A := by
        unfold distWSet
        apply le_csInf (hA.image _)
        rintro r ⟨z, hz, rfl⟩
        dsimp only
        rw [hscale z]
        exact div_le_div_of_nonneg_right (hymin z hz) hs0
      have := hle2.trans hle1
      rw [div_le_iff₀ hspos] at this
      linarith
    · -- `W = 0`
      have hWz : ∀ i, W i = 0 := by
        intro i
        have hsum : ∑ j, W j ^ 2 = 0 := by rw [← hsq, ← hszero]; ring
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (W j))).mp hsum i
          (Finset.mem_univ i)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have : distW W x y = 0 := by
        unfold distW
        exact Finset.sum_eq_zero (fun i _ => hWz i)
      rw [this, ← hszero, zero_mul]
  -- `‖W‖₂² ≤ W_{i0} · Σ W ≤ W_{i0} · t`
  have hnorm : s ^ 2 ≤ W i0 * t := by
    rw [hsq]
    calc ∑ i, W i ^ 2 ≤ ∑ i, W i0 * W i := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ i)) (hW0 i)
      _ = W i0 * ∑ i, W i := by rw [Finset.mul_sum]
      _ ≤ W i0 * t := mul_le_mul_of_nonneg_left (sum_weights_le D hD hsupp) (hW0 i0)
  -- combine
  have hmain : distDSet D x A ^ 2 ≤ W i0 * (t * dTal x A ^ 2) := by
    have h1 : distDSet D x A ≤ s * dTal x A := hdistD_le.trans hWTal
    have h2 : distDSet D x A ^ 2 ≤ (s * dTal x A) ^ 2 :=
      pow_le_pow_left₀ hdistD_nonneg h1 2
    calc distDSet D x A ^ 2 ≤ (s * dTal x A) ^ 2 := h2
      _ = s ^ 2 * dTal x A ^ 2 := by ring
      _ ≤ (W i0 * t) * dTal x A ^ 2 :=
          mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
      _ = W i0 * (t * dTal x A ^ 2) := by ring
  rcases (show (0 : ℝ) ≤ t * dTal x A ^ 2 by positivity).lt_or_eq with hpos | hzero
  · rw [div_le_iff₀ hpos]
    exact hmain
  · rw [← hzero, div_zero]
    exact hW0 i0
