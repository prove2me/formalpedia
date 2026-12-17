-- Prove2me | solution 1 for EqTransfers.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:55:51.240622+00:00
-- url     : https://prove2.me/submissions/ad9f133f-8a76-4784-9078-ec27b49bf818

import Definitions.hex_ae.hex_37.Def_EqTransfers_SETE
open EqTransfers Finset
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

private theorem pairMean (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π)
    (i j : Fin N) (hne : i ≠ j) (f : S i → S j → ℝ) :
    ∑ s, AGT.profileProb π s * f (s i) (s j) = ∑ a, ∑ b, π i a * π j b * f a b := by
  classical
  let w (a : S i) (b : S j) := Function.update (Function.update π i
    (fun x => if x = a then π i x else 0)) j (fun x => if x = b then π j x else 0)
  have eval (a : S i) (b : S j) (s : ∀ k, S k) :
      AGT.profileProb (w a b) s =
        if s i = a ∧ s j = b then AGT.profileProb π s else 0 := by
    by_cases h : s i = a ∧ s j = b
    · rw [if_pos h]
      apply prod_congr rfl; intro k _
      by_cases hi : k = i
      · subst k; simp [w, Function.update_of_ne hne, h.1]
      by_cases hj : k = j
      · subst k; simp [w, h.2]
      simp [w, Function.update_of_ne hi, Function.update_of_ne hj]
    · rw [if_neg h]
      unfold AGT.profileProb
      by_cases hi : s i = a
      · apply prod_eq_zero (mem_univ j)
        simp [w, show s j ≠ b from fun e => h ⟨hi,e⟩]
      · apply prod_eq_zero (mem_univ i)
        simp [w, Function.update_of_ne hne, hi]
  have mass (a : S i) (b : S j) : ∑ s, AGT.profileProb (w a b) s = π i a * π j b := by
    rw [show (∑ s, AGT.profileProb (w a b) s) = ∏ k, ∑ x, w a b k x from
      (Fintype.prod_sum _).symm]
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm,mem_univ j⟩)]
    have hr : (∏ k ∈ (univ.erase i).erase j, ∑ x, w a b k x) = 1 := by
      apply prod_eq_one; intro k hk
      simpa only [w, Function.update_of_ne (mem_erase.mp hk).1,
        Function.update_of_ne (mem_erase.mp (mem_erase.mp hk).2).1] using (hπ k).2
    rw [hr, mul_one]
    simp [w, Function.update_of_ne hne]
  calc
    _ = ∑ s, ∑ a, ∑ b, AGT.profileProb (w a b) s * f a b := by
      apply sum_congr rfl; intro s _
      simp [eval, ite_mul, ite_and, eq_comm]
    _ = ∑ a, ∑ b, (∑ s, AGT.profileProb (w a b) s) * f a b := by
      rw [sum_comm]; apply sum_congr rfl; intro a _
      rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by simp_rw [mass]

private theorem polyMean (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (i : Fin N) :
    AGT.expectedPayoff u π i = ∑ j ∈ nbr i, ∑ a, ∑ b, π i a * π j b * V i j a b := by
  unfold AGT.expectedPayoff
  simp_rw [hP.2.2.1, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro j hj
  exact pairMean π hπ i j (fun h => hP.1 i (h ▸ hj)) _

private theorem dev_ok (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (T : Finset (Fin N)) (b : ∀ i, S i) :
    AGT.IsMixedProfile (devProfile π T b) := by
  intro i; unfold devProfile; split
  · exact ⟨fun a => by simp [pureLottery]; split <;> norm_num, by simp [pureLottery]⟩
  · exact hπ i

private theorem singleton_dev (π : ∀ i, S i → ℝ) (j : Fin N) (b : ∀ i, S i) :
    devProfile π {j} b = unilDev π j (b j) := by
  funext k
  by_cases hk : k = j
  · subst k; simp [devProfile, unilDev]
  · simp [devProfile, unilDev, Function.update_of_ne hk, hk]

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π)
    (p : Fin N → Fin N → ℝ) (hp : IsPaymentPlan p) :
    Compatibility u π p ↔
      ∀ i j, j ≠ i → p i j ≤ AGT.expectedPayoff u π i - pairDevMin u π i j := by
  classical
  constructor
  · intro hc i j hj
    have hs := hc i {j} (singleton_subset_iff.mpr (mem_erase.mpr ⟨hj,mem_univ _⟩))
    have he : pairDevMin u π i j ≤ jointDevMin u π i {j} := by
      apply (le_inf'_iff _ _).mpr; intro b _
      rw [singleton_dev]; exact inf'_le _ (mem_univ _)
    simp only [sum_singleton] at hs
    linarith
  · intro h i T hT
    have hi : i ∉ T := fun hi => (mem_erase.mp (hT hi)).1 rfl
    have hbest (j : Fin N) := exists_mem_eq_inf' (s := (univ : Finset (S j))) univ_nonempty
      (fun c => AGT.expectedPayoff u (unilDev π j c) i)
    choose b _ hb using hbest
    let base := AGT.expectedPayoff u π i
    let E (k : Fin N) (s : S k → ℝ) := ∑ a, ∑ c, π i a * s c * V i k a c
    let delta := fun k => E k (π k) - E k (pureLottery (b k))
    have loss (R : Finset (Fin N)) (hir : i ∉ R) :
        base - AGT.expectedPayoff u (devProfile π R b) i =
          ∑ k ∈ nbr i, if k ∈ R then delta k else 0 := by
      dsimp only [base]
      rw [polyMean u nbr V hP π hπ, polyMean u nbr V hP _ (dev_ok π hπ R b), ← sum_sub_distrib]
      apply sum_congr rfl; intro k _
      by_cases hk : k ∈ R <;> simp [delta, E, devProfile, hir, hk]
    have single (j : Fin N) (hj : j ∈ T) : p i j ≤
        ∑ k ∈ nbr i, if k = j then delta k else 0 := by
      specialize h i j (mem_erase.mp (hT hj)).1
      change p i j ≤ base - (univ.inf' _ _) at h
      rw [hb, ← singleton_dev π j b, loss {j} (by simpa using (mem_erase.mp (hT hj)).1.symm)] at h
      simpa using h
    have hs := sum_le_sum single
    rw [sum_comm] at hs
    simp only [sum_ite_eq', sum_ite_eq] at hs
    have hm : jointDevMin u π i T ≤ AGT.expectedPayoff u (devProfile π T b) i :=
      inf'_le _ (mem_univ _)
    have eq := loss T hi
    change ∑ j ∈ T, p i j ≤ base - jointDevMin u π i T
    linarith
