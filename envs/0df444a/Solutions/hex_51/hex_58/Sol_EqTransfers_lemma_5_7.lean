-- Prove2me | solution 1 for EqTransfers.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:01:55.819106+00:00
-- url     : https://prove2.me/submissions/028340d7-ddd3-428f-8d27-9c8ebcc8a10d

import Theorems.hex_e9.hex_1b.Thm_EqTransfers_lemma_B_2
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


private def flat (x : ∀ i, S i → ℝ) (a : Σ i, S i) := x a.1 a.2

private def quad {α : Type*} [Fintype α] (K : α → α → ℝ) (x : α → ℝ) :=
  ∑ a, ∑ b, x a * x b * K a b

private def lin {α : Type*} [Fintype α] (K : α → α → ℝ) (x : α → ℝ) (a : α) :=
  ∑ b, (K a b + K b a) * x b

private theorem expandQ {α : Type*} [Fintype α] (K : α → α → ℝ) (x y : α → ℝ) :
    quad K y = quad K x + ∑ a, lin K x a * (y a-x a) + quad K (y-x) := by
  classical
  have cross : (∑ a, ∑ b, K b a * x b * (y a-x a)) =
      ∑ a, ∑ b, K a b * x a * (y b-x b) := sum_comm
  simp only [quad, lin, sum_mul, add_mul, sum_add_distrib, Pi.sub_apply]
  rw [cross]
  simp only [← sum_add_distrib]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _; ring

private theorem matrixEst {α : Type*} [Fintype α] (K : α → α → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (d : α → ℝ) :
    (∑ a, (lin K d a)^2) ≤ (2*(Fintype.card α : ℝ))^2 * (∑ a, (d a)^2) ∧
    |quad K d| ≤ (Fintype.card α : ℝ) * (∑ a, (d a)^2) := by
  classical
  let A := ∑ a, |d a|
  have hA : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hCS : A^2 ≤ (Fintype.card α : ℝ) * (∑ a, (d a)^2) := by
    simpa [A,sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1:ℝ)) (fun a => |d a|)
  have hl (a : α) : |lin K d a| ≤ 2*A := by
    apply (abs_sum_le_sum_abs ..).trans
    rw [show 2*A = ∑ b, 2*|d b| by rw [← mul_sum]]
    apply sum_le_sum; intro b _
    rw [abs_mul]
    gcongr
    exact (abs_add_le ..).trans (by linarith [hK a b, hK b a])
  constructor
  · calc
      _ ≤ ∑ a : α, (2*A)^2 := sum_le_sum fun a _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hl a) 2
      _ ≤ _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card α)) (sub_nonneg.mpr hCS)]
  · apply le_trans _ hCS
    rw [pow_two, show A*A = ∑ a, ∑ b, |d a| * |d b| by simp [A, sum_mul,mul_sum]; exact sum_comm]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum; intro a _
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum; intro b _
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) (hK a b)

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V)
    (π π' : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π) (hπ' : AGT.IsMixedProfile π') :
    (∃ c : Fin N → ℝ,
      eNorm (gradSW u π' - gradSW u π - (fun i (_ : S i) => c i)) ≤
        2 * ((N : ℝ) * (maxActions S : ℝ)) * eNorm (π' - π)) ∧
      |socialWelfare u π' - socialWelfare u π - pInner (gradSW u π) (π' - π)| ≤
        ((N : ℝ) * (maxActions S : ℝ)) * ∑ i, blockSqNorm (π' i - π i) := by
  classical
  let K := fun (a b : Σ i, S i) => if b.1 ∈ nbr a.1 then V a.1 b.1 a.2 b.2 else 0
  have hK (a b) : |K a b| ≤ 1 := by
    dsimp only [K]; split
    next hb => rw [abs_of_nonneg (hP.2.1 _ _ hb _ _).1]; exact (hP.2.1 _ _ hb _ _).2
    next => norm_num
  have hQ (x : ∀ i,S i → ℝ) (hx : AGT.IsMixedProfile x) :
      quad K (flat x) = socialWelfare u x := by
    unfold quad socialWelfare
    rw [Fintype.sum_sigma]
    apply sum_congr rfl; intro i _
    simp only [Fintype.sum_sigma, K, flat, mul_ite, mul_zero]
    rw [sum_comm, polyMean u nbr V hP x hx]
    rw [← Fintype.sum_extend_by_zero (nbr i)]
    apply sum_congr rfl; intro j _
    by_cases hj : j ∈ nbr i <;> simp [hj]
  let shift (x : ∀ i,S i → ℝ) (i : Fin N) :=
    socialWelfare u x - ∑ a, lin K (flat x) ⟨i,a⟩ * x i a
  have hg (x : ∀ i,S i → ℝ) (hx : AGT.IsMixedProfile x) (i : Fin N) (c : S i) :
      gradSW u x i c = lin K (flat x) ⟨i,c⟩ + shift x i := by
    let z := unilDev x i c
    have hz : AGT.IsMixedProfile z := by
      intro j; by_cases hj : j = i
      · subst j; simp only [z,unilDev,Function.update_self]
        exact ⟨fun a => by simp [pureLottery]; split <;> norm_num, by simp [pureLottery]⟩
      · simpa [z,unilDev,Function.update_of_ne hj] using hx j
    have hd (a : Σ i,S i) (ha : a.1 ≠ i) : flat z a - flat x a = 0 := by
      simp [flat,z,unilDev,Function.update_of_ne ha]
    have hzero : quad K (flat z - flat x) = 0 := by
      apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
      by_cases ha : a.1 = i <;> by_cases hb : b.1 = i
      · simp [K,ha,hb,hP.1 i]
      · simp [Pi.sub_apply, hd b hb]
      · simp [Pi.sub_apply, hd a ha]
      · simp [Pi.sub_apply, hd a ha]
    have HE := expandQ K (flat x) (flat z)
    rw [hQ x hx, hQ z hz, hzero, add_zero, Fintype.sum_sigma] at HE
    rw [sum_eq_single i] at HE
    · rw [lemma_B_2 u x hx]
      change socialWelfare u z = _
      simp only [flat, z, unilDev, Function.update_self, mul_sub, sum_sub_distrib,
        pureLottery, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at HE
      dsimp only [shift,z,unilDev]; linarith
    · intro b _ hb; apply sum_eq_zero; intro a _
      simp [hd ⟨b,a⟩ hb]
    · simp
  let d := flat π' - flat π
  have hlin (a) : lin K (flat π') a - lin K (flat π) a = lin K d a := by
    simp [lin,d,mul_sub,sum_sub_distrib]
  have hcard : (Fintype.card (Σ i,S i) : ℝ) ≤ (N : ℝ) * maxActions S := by
    exact_mod_cast (show Fintype.card (Σ i,S i) ≤ N * maxActions S by
      rw [Fintype.card_sigma]; simpa [maxActions] using sum_le_sum (s := univ)
        (fun i _ => le_sup (f := fun j => Fintype.card (S j)) (mem_univ i)))
  obtain ⟨h1,h2⟩ := matrixEst K hK d
  have hnorm : (∑ a, d a^2) = sqNorm (π'-π) := by rw [Fintype.sum_sigma]; rfl
  constructor
  · refine ⟨fun i => shift π' i - shift π i, ?_⟩
    have hid (i : Fin N) (a : S i) : gradSW u π' i a - gradSW u π i a -
        (shift π' i - shift π i) = lin K d ⟨i,a⟩ := by
      rw [hg π' hπ', hg π hπ]; linarith [hlin ⟨i,a⟩]
    simp only [eNorm, sqNorm, Pi.sub_apply, hid]
    rw [← Fintype.sum_sigma (fun a : Σ i,S i => (lin K d a)^2)]
    have hs := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hnorm] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (by gcongr) (Real.sqrt_nonneg _))
  · have HE := expandQ K (flat π) (flat π')
    rw [hQ _ hπ, hQ _ hπ', Fintype.sum_sigma] at HE
    have he : pInner (gradSW u π) (π'-π) =
        ∑ i, ∑ a, lin K (flat π) ⟨i,a⟩ * (π' i a - π i a) := by
      unfold pInner; apply sum_congr rfl; intro i _
      simp only [Pi.sub_apply,hg π hπ,add_mul,sum_add_distrib,← mul_sum,sum_sub_distrib,
        (hπ' i).2,(hπ i).2,sub_self,mul_zero,add_zero]
    rw [he, show socialWelfare u π' - socialWelfare u π -
      (∑ i, ∑ a, lin K (flat π) ⟨i,a⟩ * (π' i a - π i a)) = quad K d by
        dsimp only [flat] at HE; linarith]
    rw [hnorm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun i _ => sum_nonneg fun a _ => sq_nonneg _))
