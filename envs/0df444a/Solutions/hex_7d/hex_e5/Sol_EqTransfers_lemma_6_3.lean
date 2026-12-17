-- Prove2me | solution 1 for EqTransfers.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:07:08.240515+00:00
-- url     : https://prove2.me/submissions/a1627e19-9e58-43d0-8df3-5676ba67401d

import Definitions.hex_2e.hex_05.Def_EqTransfers_Algorithm1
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

private theorem explore_ok {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (π : ∀ i,S i → ℝ) (hp : AGT.IsMixedProfile π) :
    AGT.IsMixedProfile (explore γ π) := by
  intro i
  constructor
  · intro a; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hγ1) ((hp i).1 a)) (by positivity)
  · simp [explore,sum_add_distrib,← mul_sum,(hp i).2,nsmul_eq_mul, Fintype.card_ne_zero, mul_div_cancel₀]

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (nbr : Fin N → Finset (Fin N))
    (V : ∀ i j, S i → S j → ℝ) (hP : IsPolymatrix u nbr V) (hsym : IsSymmetricNbr nbr)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (π : ∀ i, S i → ℝ) (hπ : AGT.IsMixedProfile π)
    (i : Fin N) (a : S i) :
    ∑ s : (∀ j, S j), AGT.profileProb (explore γ π) s * estimate nbr V γ π s i a =
      gradSW u (explore γ π) i a -
        ∑ j ∈ nbr i, ∑ b : S j,
          (univ.inf' univ_nonempty (fun c : S i => V j i b c)) * explore γ π j b -
        ∑ j ∈ univ.erase i, ∑ k ∈ (nbr j).erase i, ∑ b : S j, ∑ b' : S k,
          V j k b b' * explore γ π j b * explore γ π k b' := by
  classical
  let p := explore γ π
  have hp : AGT.IsMixedProfile p := explore_ok hγ0 hγ1 π hπ
  let z := unilDev p i a
  have hz : AGT.IsMixedProfile z := by
    intro j; by_cases hj : j = i
    · subst j; simp only [z,unilDev,Function.update_self]
      exact ⟨fun b => by simp [pureLottery]; split <;> norm_num, by simp [pureLottery]⟩
    · simpa [z,unilDev,Function.update_of_ne hj] using hp j
  have hpos : 0 < p i a := (div_pos hγ0 (by positivity : (0:ℝ) < Fintype.card (S i))).trans_le
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hγ1) ((hπ i).1 a)))
  let edge (j : Fin N) (s : ∀ k,S k) := V i j (s i) (s j) + edgePayment V j i (s j) (s i)
  have weighted (s : ∀ j,S j) : AGT.profileProb p s * estimate nbr V γ π s i a =
      AGT.profileProb z s * ∑ j ∈ nbr i, edge j s := by
    have he : ∏ k ∈ univ.erase i, z k (s k) = ∏ k ∈ univ.erase i, p k (s k) := by
      apply prod_congr rfl; intro k hk; simp [z,unilDev,Function.update_of_ne (mem_erase.mp hk).1]
    unfold AGT.profileProb
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun k => z k (s k)) (mem_univ i), he]
    by_cases ha : a = s i
    · simp only [estimate,if_pos ha,z,unilDev,Function.update_self,pureLottery,if_pos ha.symm,one_mul]
      change p i (s i) * _ * (1/p i (s i) * _) = _
      dsimp only [edge]
      field_simp [ha ▸ hpos.ne']
    · simp [estimate,ha,z,unilDev,pureLottery,Ne.symm ha]
  let base (j k : Fin N) := ∑ b, ∑ c, p j b * p k c * V j k b c
  let incoming (j : Fin N) := ∑ b, p j b * V j i b a
  let shift (j : Fin N) := ∑ b, (univ.inf' univ_nonempty (fun c => V j i b c)) * p j b
  let own (j : Fin N) := ∑ b, p j b * V i j a b
  have zedge (j) (hj : j ∈ nbr i) : ∑ s, AGT.profileProb z s * edge j s =
      own j + incoming j - shift j := by
    have hji : j ≠ i := fun he => hP.1 i (he ▸ hj)
    rw [show (∑ s, AGT.profileProb z s * edge j s) =
        ∑ c, ∑ b, z i c * z j b * (V i j c b + edgePayment V j i b c) from
          pairMean z hz i j hji.symm (fun c b => V i j c b + edgePayment V j i b c)]
    simp [z,unilDev,Function.update_of_ne hji,pureLottery,ite_mul,mul_ite,
      edgePayment, own,incoming,shift, mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_comm]; ring
  have zi : AGT.expectedPayoff u z i = ∑ j ∈ nbr i, own j := by
    rw [polyMean u nbr V hP z hz]; apply sum_congr rfl; intro j hj
    have hji : j ≠ i := fun he => hP.1 i (he ▸ hj)
    simp [z,unilDev,Function.update_of_ne hji,pureLottery,ite_mul,mul_ite,own]
  have zj (j) (hj : j ∈ univ.erase i) : AGT.expectedPayoff u z j =
      (if j ∈ nbr i then incoming j else 0) + ∑ k ∈ (nbr j).erase i, base j k := by
    have hji := (mem_erase.mp hj).1
    rw [polyMean u nbr V hP z hz]
    have rest : ∑ k ∈ (nbr j).erase i, (∑ b, ∑ c, z j b * z k c * V j k b c) =
        ∑ k ∈ (nbr j).erase i, base j k := by
      apply sum_congr rfl; intro k hk
      simp [base,z,unilDev,Function.update_of_ne hji, Function.update_of_ne (mem_erase.mp hk).1]
    by_cases hn : j ∈ nbr i
    · rw [← add_sum_erase _ _ ((hsym i j).1 hn),rest,if_pos hn]
      simp [z,unilDev,Function.update_of_ne hji,pureLottery,ite_mul,mul_ite,incoming]
    · rw [if_neg hn,zero_add,← rest,erase_eq_of_notMem (fun h => hn ((hsym i j).2 h))]
  have hjmem : nbr i ⊆ univ.erase i := fun j hj => mem_erase.mpr ⟨fun e => hP.1 i (e ▸ hj),mem_univ _⟩
  have hh : (∑ j ∈ univ.erase i, if j ∈ nbr i then incoming j else 0) =
      ∑ j ∈ nbr i, incoming j := by
    rw [← sum_filter]; congr 1; ext j; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hjmem h,h⟩⟩
  rw [lemma_B_2 u _ hp]
  change (∑ s, AGT.profileProb p s * estimate nbr V γ π s i a) =
    (∑ j, AGT.expectedPayoff u z j) - (∑ j ∈ nbr i, shift j) - ∑ j ∈ univ.erase i, ∑ k ∈ (nbr j).erase i, _
  simp_rw [weighted,mul_sum]; rw [sum_comm,← add_sum_erase _ (AGT.expectedPayoff u z) (mem_univ i),zi]
  rw [sum_congr rfl zedge, sum_congr rfl zj, sum_add_distrib,hh, sum_sub_distrib,sum_add_distrib]
  dsimp only [base,p]; simp only [mul_comm, mul_left_comm, mul_assoc]; ring
