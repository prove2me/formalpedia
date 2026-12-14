-- Prove2me | solution 1 for BBAbelianDecomp.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:44:43.705006+00:00
-- url     : https://prove2.me/submissions/fe15f8ed-d1b6-4b80-ac83-68a1486c87c0

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

open BBAbelianDecomp

namespace P2M_8ce0d069

open Finset

variable {G : Type} [Fintype G] [DecidableEq G]

lemma mu1_eq (X d : ℕ) (A : Fin d → G) :
    subsetSampleLaw (G := G) X d A =
      (1 / ((subsetsOfSize G X).card : ℝ)) * ∑ 𝒳 ∈ subsetsOfSize G X,
        (if ∀ i, A i ∈ 𝒳 then (1:ℝ) else 0) / ((X : ℝ) ^ d) := by
  unfold subsetSampleLaw probSubsetSample
  congr 1
  apply Finset.sum_congr rfl
  intro 𝒳 h𝒳
  have hcard : 𝒳.card = X := (Finset.mem_powersetCard.mp h𝒳).2
  rw [hcard]
  congr 1
  have : ((Fintype.piFinset fun _ : Fin d => 𝒳).filter (fun g => g = A)) =
      if A ∈ Fintype.piFinset (fun _ : Fin d => 𝒳) then {A} else ∅ := by
    ext x
    simp only [Finset.mem_filter]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨h, rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro hx rfl; exact h hx
  rw [Finset.filter_congr_decidable, this]
  simp only [Fintype.mem_piFinset]
  split_ifs <;> simp

omit [DecidableEq G] in
lemma card_S_pos {X : ℕ} (hXN : X ≤ Fintype.card G) : 0 < (subsetsOfSize G X).card := by
  unfold subsetsOfSize
  rw [Finset.card_powersetCard, Finset.card_univ]
  exact Nat.choose_pos hXN

lemma card_mem_pi (𝒳 : Finset G) (d : ℕ) :
    (Finset.univ.filter (fun A : Fin d → G => ∀ i, A i ∈ 𝒳)).card = 𝒳.card ^ d := by
  have : Finset.univ.filter (fun A : Fin d → G => ∀ i, A i ∈ 𝒳) =
      Fintype.piFinset (fun _ => 𝒳) := by
    ext A; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp

lemma card_inj_mem (𝒳 : Finset G) (d : ℕ) :
    (Finset.univ.filter (fun A : Fin d → G => Function.Injective A ∧ ∀ i, A i ∈ 𝒳)).card =
      𝒳.card.descFactorial d := by
  rw [← Fintype.card_subtype]
  have e : {A : Fin d → G // Function.Injective A ∧ ∀ i, A i ∈ 𝒳} ≃ (Fin d ↪ 𝒳) :=
    { toFun := fun A => ⟨fun i => ⟨A.1 i, A.2.2 i⟩, fun i j h => A.2.1 (congrArg Subtype.val h)⟩
      invFun := fun e => ⟨fun i => (e i : G), fun i j h => e.injective (Subtype.ext h),
        fun i => (e i).2⟩
      left_inv := fun A => rfl
      right_inv := fun e => rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq]
  simp

lemma sum_ite_mu1 (X d : ℕ) (P : (Fin d → G) → Prop) [DecidablePred P] :
    ∑ A, (if P A then subsetSampleLaw (G := G) X d A else 0) =
      (1 / ((subsetsOfSize G X).card : ℝ)) * ∑ 𝒳 ∈ subsetsOfSize G X,
        ((Finset.univ.filter (fun A : Fin d → G => P A ∧ ∀ i, A i ∈ 𝒳)).card : ℝ) /
          ((X : ℝ) ^ d) := by
  have h1 : ∀ A : Fin d → G, (if P A then subsetSampleLaw (G := G) X d A else 0) =
      (1 / ((subsetsOfSize G X).card : ℝ)) * ∑ 𝒳 ∈ subsetsOfSize G X,
        (if P A ∧ ∀ i, A i ∈ 𝒳 then (1:ℝ) else 0) / ((X : ℝ) ^ d) := by
    intro A
    rw [mu1_eq]
    by_cases hP : P A
    · simp [hP]
    · simp [hP]
  rw [Finset.sum_congr rfl (fun A _ => h1 A), ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro 𝒳 _
  rw [← Finset.sum_div, Finset.sum_boole]

lemma sum_mu1 (X d : ℕ) (hX : 1 ≤ X) (hXN : X ≤ Fintype.card G) :
    ∑ A, subsetSampleLaw (G := G) X d A = 1 := by
  have := sum_ite_mu1 (G := G) X d (fun _ => True)
  simp only [if_true, true_and] at this
  rw [this]
  have hS := card_S_pos (G := G) hXN
  have h2 : ∀ 𝒳 ∈ subsetsOfSize G X,
      ((Finset.univ.filter (fun A : Fin d → G => ∀ i, A i ∈ 𝒳)).card : ℝ) / ((X:ℝ)^d) = 1 := by
    intro 𝒳 h𝒳
    rw [card_mem_pi, (Finset.mem_powersetCard.mp h𝒳).2]
    have : (X:ℝ)^d ≠ 0 := by
      have : (0:ℝ) < X := by exact_mod_cast hX
      positivity
    push_cast
    field_simp
  rw [Finset.sum_congr rfl h2]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((subsetsOfSize G X).card : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  field_simp

lemma sum_mu1_inj (X d : ℕ) (hXN : X ≤ Fintype.card G) :
    ∑ A, (if Function.Injective A then subsetSampleLaw (G := G) X d A else 0) =
      (X.descFactorial d : ℝ) / ((X : ℝ) ^ d) := by
  rw [sum_ite_mu1]
  have hS := card_S_pos (G := G) hXN
  have h2 : ∀ 𝒳 ∈ subsetsOfSize G X,
      ((Finset.univ.filter (fun A : Fin d → G => Function.Injective A ∧ ∀ i, A i ∈ 𝒳)).card : ℝ)
        / ((X:ℝ)^d) = (X.descFactorial d : ℝ) / ((X : ℝ) ^ d) := by
    intro 𝒳 h𝒳
    rw [card_inj_mem, (Finset.mem_powersetCard.mp h𝒳).2]
  rw [Finset.sum_congr rfl h2]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have : ((subsetsOfSize G X).card : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  field_simp

lemma desc_pow (X N : ℕ) (hXN : X ≤ N) (d : ℕ) :
    X.descFactorial d * N ^ d ≤ X ^ d * N.descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : (X - d) * N ≤ X * (N - d) := by
      rw [Nat.sub_mul, Nat.mul_sub]
      apply Nat.sub_le_sub_left
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left d hXN
    calc (X - d) * X.descFactorial d * (N ^ d * N)
        = (X.descFactorial d * N ^ d) * ((X - d) * N) := by ring
      _ ≤ (X ^ d * N.descFactorial d) * (X * (N - d)) := Nat.mul_le_mul ih h2
      _ = X ^ d * X * ((N - d) * N.descFactorial d) := by ring

lemma choose_ineq (N X d : ℕ) (hdX : d ≤ X) (hXN : X ≤ N) :
    (N - d).choose (X - d) * N ^ d ≤ N.choose X * X ^ d := by
  have h1 := Nat.choose_mul (n := N) (k := X) (s := d) hdX
  have h2 := desc_pow X N hXN d
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h2
  have h3 : X.choose d * N ^ d ≤ X ^ d * N.choose d := by
    have hf : 0 < d.factorial := Nat.factorial_pos d
    have : d.factorial * (X.choose d * N ^ d) ≤ d.factorial * (X ^ d * N.choose d) := by
      calc d.factorial * (X.choose d * N ^ d) = d.factorial * X.choose d * N ^ d := by ring
        _ ≤ X ^ d * (d.factorial * N.choose d) := h2
        _ = d.factorial * (X ^ d * N.choose d) := by ring
    exact Nat.le_of_mul_le_mul_left this hf
  have hpos : 0 < N.choose d := Nat.choose_pos (hdX.trans hXN)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc N.choose d * ((N - d).choose (X - d) * N ^ d)
      = (N.choose d * (N - d).choose (X - d)) * N ^ d := by ring
    _ = (N.choose X * X.choose d) * N ^ d := by rw [h1]
    _ = N.choose X * (X.choose d * N ^ d) := by ring
    _ ≤ N.choose X * (X ^ d * N.choose d) := Nat.mul_le_mul_left _ h3
    _ = N.choose d * (N.choose X * X ^ d) := by ring

lemma mu1_le_of_inj (X d : ℕ) (hX : 1 ≤ X) (hXN : X ≤ Fintype.card G) (A : Fin d → G)
    (hA : Function.Injective A) :
    subsetSampleLaw (G := G) X d A ≤ 1 / ((Fintype.card G : ℝ) ^ d) := by
  rw [mu1_eq, ← Finset.sum_div, Finset.sum_boole]
  set T := Finset.univ.image A with hTdef
  have hT : T.card = d := by rw [Finset.card_image_of_injective _ hA]; simp
  have hfilt : (subsetsOfSize G X).filter (fun 𝒳 => ∀ i, A i ∈ 𝒳) =
      (Finset.univ.powersetCard X).filter (T ⊆ ·) := by
    unfold subsetsOfSize
    apply Finset.filter_congr
    intro 𝒳 _
    simp [T, Finset.image_subset_iff]
  rw [hfilt]
  have hS := card_S_pos (G := G) hXN
  have hSR : (0:ℝ) < ((subsetsOfSize G X).card : ℝ) := by exact_mod_cast hS
  have hXR : (0:ℝ) < (X:ℝ) := by exact_mod_cast hX
  have hNR : (0:ℝ) < (Fintype.card G : ℝ) := by
    have : 0 < Fintype.card G := lt_of_lt_of_le hX hXN
    exact_mod_cast this
  by_cases hdX : d ≤ X
  · rw [Finset.card_filter_powersetCard_subset T Finset.univ X (Finset.subset_univ _)
      (by rw [hT]; exact hdX), hT, Finset.card_univ]
    have key := choose_ineq (Fintype.card G) X d hdX hXN
    have keyR : (((Fintype.card G - d).choose (X - d) : ℕ) : ℝ) * (Fintype.card G : ℝ) ^ d ≤
        ((subsetsOfSize G X).card : ℝ) * (X : ℝ) ^ d := by
      unfold subsetsOfSize
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact_mod_cast key
    have hlhs : 1 / ((subsetsOfSize G X).card : ℝ) *
        ((((Fintype.card G - d).choose (X - d) : ℕ) : ℝ) / (X : ℝ) ^ d) =
        (((Fintype.card G - d).choose (X - d) : ℕ) : ℝ) /
          (((subsetsOfSize G X).card : ℝ) * (X : ℝ) ^ d) := by
      field_simp
    rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have : (Finset.univ.powersetCard X).filter (T ⊆ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro 𝒳 h𝒳 hT𝒳
      have h1 := Finset.card_le_card hT𝒳
      rw [hT, (Finset.mem_powersetCard.mp h𝒳).2] at h1
      exact hdX h1
    rw [this]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
    positivity

lemma desc_bound (X : ℕ) (hX : 1 ≤ X) (d : ℕ) :
    1 - (X.descFactorial d : ℝ) / ((X : ℝ) ^ d) ≤ (d : ℝ) ^ 2 / (X : ℝ) := by
  have hXR : (0:ℝ) < (X:ℝ) := by exact_mod_cast hX
  induction d with
  | zero => simp
  | succ d ih =>
    have hp0 : 0 ≤ (X.descFactorial d : ℝ) / ((X : ℝ) ^ d) := by positivity
    have hp1 : (X.descFactorial d : ℝ) / ((X : ℝ) ^ d) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.descFactorial_le_pow X d
    rw [Nat.descFactorial_succ]
    by_cases hdX : d ≤ X
    · have hcast : ((X - d : ℕ) : ℝ) = (X : ℝ) - d := by
        rw [Nat.cast_sub hdX]
      have : ((((X - d) * X.descFactorial d : ℕ)) : ℝ) / ((X : ℝ) ^ (d + 1)) =
          (X.descFactorial d : ℝ) / ((X : ℝ) ^ d) * (1 - (d : ℝ) / X) := by
        push_cast
        rw [hcast, pow_succ]
        field_simp
      rw [this]
      set p := (X.descFactorial d : ℝ) / ((X : ℝ) ^ d)
      have h3 : 1 - p * (1 - (d:ℝ) / X) = (1 - p) + p * ((d:ℝ) / X) := by ring
      rw [h3]
      have h4 : p * ((d:ℝ) / X) ≤ (d:ℝ) / X := by
        have : 0 ≤ (d:ℝ) / X := by positivity
        nlinarith
      have h5 : (d:ℝ) ^ 2 / X + (d:ℝ) / X ≤ ((d + 1 : ℕ) : ℝ) ^ 2 / X := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hXR.le
        push_cast
        nlinarith
      linarith
    · have : X - d = 0 := by omega
      rw [this]
      simp only [zero_mul, Nat.cast_zero, zero_div, sub_zero]
      rw [le_div_iff₀ hXR, one_mul]
      have : X ≤ (d + 1) ^ 2 := by nlinarith
      exact_mod_cast this

lemma Xparam_pos (n : ℕ) : 1 ≤ Xparam n := by
  unfold Xparam
  rw [Nat.one_le_ceil_iff]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · apply Real.rpow_pos_of_pos
    exact_mod_cast h

lemma main_bound (X d : ℕ) (hX : 1 ≤ X) (hXN : X ≤ Fintype.card G) :
    tv (subsetSampleLaw (G := G) X d) (unif (Fin d → G)) ≤ 1 * (d : ℝ) ^ 2 / (X : ℝ) := by
  set μ := subsetSampleLaw (G := G) X d with hμdef
  set ν := unif (Fin d → G) with hνdef
  have hμ0 : ∀ A, 0 ≤ μ A := by
    intro A
    rw [hμdef, mu1_eq]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro 𝒳 _
    apply div_nonneg (by split_ifs <;> norm_num) (by positivity)
  have hν : ∀ A, ν A = 1 / ((Fintype.card G : ℝ) ^ d) := by
    intro A; simp [hνdef, unif]
  have hν0 : ∀ A, 0 ≤ ν A := by intro A; rw [hν]; positivity
  have hNR : (0:ℝ) < (Fintype.card G : ℝ) := by
    have : 0 < Fintype.card G := lt_of_lt_of_le hX hXN
    exact_mod_cast this
  have hsumν : ∑ A, ν A = 1 := by
    simp only [hν, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have : (Fintype.card G : ℝ) ^ d ≠ 0 := by positivity
    field_simp
  have hsumμ : ∑ A, μ A = 1 := sum_mu1 X d hX hXN
  have hinj : ∑ A, (if Function.Injective A then μ A else 0) =
      (X.descFactorial d : ℝ) / ((X : ℝ) ^ d) := sum_mu1_inj X d hXN
  have hpt : ∀ A, |μ A - ν A| ≤ μ A + ν A - 2 * (if Function.Injective A then μ A else 0) := by
    intro A
    split_ifs with hA
    · have := mu1_le_of_inj X d hX hXN A hA
      rw [← hν A] at this
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h1 := hμ0 A
      have h2 := hν0 A
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : ∑ A, |μ A - ν A| ≤ 2 - 2 * ((X.descFactorial d : ℝ) / ((X : ℝ) ^ d)) := by
    calc ∑ A, |μ A - ν A|
        ≤ ∑ A, (μ A + ν A - 2 * (if Function.Injective A then μ A else 0)) :=
          Finset.sum_le_sum (fun A _ => hpt A)
      _ = ∑ A, μ A + ∑ A, ν A - 2 * ∑ A, (if Function.Injective A then μ A else 0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 - 2 * ((X.descFactorial d : ℝ) / ((X : ℝ) ^ d)) := by
          rw [hsumμ, hsumν, hinj]; ring
  have hdb := desc_bound X hX d
  unfold tv
  rw [one_mul]
  linarith

end P2M_8ce0d069

theorem solution : ∃ C : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (d : ℕ),
    Xparam (Nat.clog 2 (Fintype.card G)) ≤ Fintype.card G →
    tv (subsetSampleLaw (Xparam (Nat.clog 2 (Fintype.card G))) d) (unif (Fin d → G)) ≤
      C * (d : ℝ) ^ 2 / (Xparam (Nat.clog 2 (Fintype.card G)) : ℝ) := by
  refine ⟨1, fun G _ _ _ d hX => ?_⟩
  exact P2M_8ce0d069.main_bound _ d (P2M_8ce0d069.Xparam_pos _) hX
