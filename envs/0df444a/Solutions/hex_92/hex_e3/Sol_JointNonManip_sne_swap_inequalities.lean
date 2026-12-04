-- Prove2me | solution 1 for JointNonManip.sne_swap_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T06:40:10.736572+00:00
-- url     : https://prove2.me/submissions/897b0bc5-46b7-482f-8eb5-c4d1ddead0b2

import Mathlib
import Definitions.hex_73.hex_ed.Def_JointNonManip_RepeatedPlay

open JointNonManip

variable {A0 : Type} [Fintype A0] [DecidableEq A0]
variable {L : Type} [Fintype L] [DecidableEq L]
variable {Act : L → Type} [∀ i, Fintype (Act i)] [∀ i, DecidableEq (Act i)]

theorem solution [Nonempty A0] [∀ i, Nonempty (Act i)]
    (u : L → A0 × ((i : L) → Act i) → ℝ) (hu : ∀ i a, |u i a| ≤ 1) :
    ∀ μ ∈ SNE u, ∀ (i : L) (ϕ : Act i → Act i), swapGain u i ϕ μ ≤ 0 := by
  classical
  intro μ hμ i ϕ
  have hconv : Convex ℝ {μ : A0 × ((i : L) → Act i) → ℝ | swapGain u i ϕ μ ≤ 0} := by
    intro μ₁ h₁ μ₂ h₂ a b ha hb hab
    show swapGain u i ϕ (a • μ₁ + b • μ₂) ≤ 0
    have e : swapGain u i ϕ (a • μ₁ + b • μ₂) =
        a * swapGain u i ϕ μ₁ + b * swapGain u i ϕ μ₂ := by
      unfold swapGain
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    have t1 := mul_nonpos_of_nonneg_of_nonpos ha (h₁ : swapGain u i ϕ μ₁ ≤ 0)
    have t2 := mul_nonpos_of_nonneg_of_nonpos hb (h₂ : swapGain u i ϕ μ₂ ≤ 0)
    linarith
  refine convexHull_min ?_ hconv hμ
  rintro ν ⟨y, x, hy, hN, rfl⟩
  show swapGain u i ϕ (otimes y (AGT.profileProb x)) ≤ 0
  obtain ⟨hmp, hnash⟩ := hN
  have hxi := hmp i
  have hsplit : ∀ (z : (j : L) → Act j → ℝ) (a : (j : L) → Act j), (∀ j, j ≠ i → z j = x j) →
      AGT.profileProb z a = z i (a i) * (∏ j ∈ ({i}ᶜ : Finset L), x j ((a) j)) := by
    intro z a hz
    unfold AGT.profileProb
    rw [Fintype.prod_eq_mul_prod_compl i]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [hz j (by simpa using hj)]
  have hW : ∀ (a : (j : L) → Act j) (b : Act i), (∏ j ∈ ({i}ᶜ : Finset L), x j ((Function.update a i b) j)) = (∏ j ∈ ({i}ᶜ : Finset L), x j ((a) j)) := by
    intro a b
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := by simpa using hj
    rw [Function.update_of_ne hji]
  have hD : ∀ b' : Act i,
      ∑ a : (j : L) → Act j, (if a i = b' then (∏ j ∈ ({i}ᶜ : Finset L), x j ((a) j)) * (inducedUtility u y) i a else 0) ≤ AGT.expectedPayoff (inducedUtility u y) x i := by
    intro b'
    have hl : AGT.IsLottery (pointMass b') := by
      refine ⟨fun a => ?_, ?_⟩
      · unfold pointMass
        split_ifs <;> norm_num
      · unfold pointMass
        simp
    have h := hnash i (pointMass b') hl
    have e : AGT.expectedPayoff (inducedUtility u y) (Function.update x i (pointMass b')) i =
        ∑ a : (j : L) → Act j, (if a i = b' then (∏ j ∈ ({i}ᶜ : Finset L), x j ((a) j)) * (inducedUtility u y) i a else 0) := by
      unfold AGT.expectedPayoff
      apply Finset.sum_congr rfl
      intro a _
      rw [hsplit _ a (fun j hj => Function.update_of_ne hj _ _), Function.update_self]
      unfold pointMass
      split_ifs <;> ring
    rw [e] at h
    exact h
  have hC : ∀ b b' : Act i,
      ∑ a : (j : L) → Act j, (if a i = b then (∏ j ∈ ({i}ᶜ : Finset L), x j ((a) j)) * (inducedUtility u y) i (Function.update a i b') else 0) =
        ∑ a : (j : L) → Act j, (if a i = b' then (∏ j ∈ ({i}ᶜ : Finset L), x j ((a) j)) * (inducedUtility u y) i a else 0) := by
    intro b b'
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_nbij' (fun a => Function.update a i b') (fun a => Function.update a i b)
    · intro a _
      simp
    · intro a _
      simp
    · intro a ha
      have hab : a i = b := by simpa using ha
      rw [Function.update_idem, ← hab, Function.update_eq_self]
    · intro a ha
      have hab : a i = b' := by simpa using ha
      rw [Function.update_idem, ← hab, Function.update_eq_self]
    · intro a _
      rw [hW]
  have hmain : ∑ a : (j : L) → Act j,
      AGT.profileProb x a * (inducedUtility u y) i (Function.update a i (ϕ (a i))) ≤ AGT.expectedPayoff (inducedUtility u y) x i := by
    calc ∑ a : (j : L) → Act j, AGT.profileProb x a * (inducedUtility u y) i (Function.update a i (ϕ (a i)))
        = ∑ a : (j : L) → Act j, ∑ b : Act i,
            x i b * (if a i = b then (∏ j ∈ ({i}ᶜ : Finset L), x j ((a) j)) * (inducedUtility u y) i (Function.update a i (ϕ b)) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_eq_single (a i)]
          · rw [if_pos rfl, hsplit x a (fun _ _ => rfl)]
            ring
          · intro b _ hb
            rw [if_neg (Ne.symm hb), mul_zero]
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ = ∑ b : Act i, x i b * ∑ a : (j : L) → Act j,
            (if a i = b then (∏ j ∈ ({i}ᶜ : Finset L), x j ((a) j)) * (inducedUtility u y) i (Function.update a i (ϕ b)) else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
      _ ≤ ∑ b : Act i, x i b * AGT.expectedPayoff (inducedUtility u y) x i := by
          apply Finset.sum_le_sum
          intro b _
          apply mul_le_mul_of_nonneg_left _ (hxi.1 b)
          rw [hC b (ϕ b)]
          exact hD (ϕ b)
      _ = AGT.expectedPayoff (inducedUtility u y) x i := by rw [← Finset.sum_mul, hxi.2, one_mul]
  have hsg : swapGain u i ϕ (otimes y (AGT.profileProb x)) =
      (∑ a : (j : L) → Act j, AGT.profileProb x a * (inducedUtility u y) i (Function.update a i (ϕ (a i)))) -
        AGT.expectedPayoff (inducedUtility u y) x i := by
    unfold swapGain otimes AGT.expectedPayoff
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    show ∑ c, y c * AGT.profileProb x a *
        (u i (c, Function.update a i (ϕ (a i))) - u i (c, a)) = _
    simp only [inducedUtility]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hsg]
  linarith
