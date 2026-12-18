-- Prove2me | solution 1 for ChaosAutobid.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:32:09.159904+00:00
-- url     : https://prove2.me/submissions/f35dcd5f-10f4-4356-a60d-57d88f2d095f

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete

namespace ChaosAutobid.Diag

open ChaosAutobid

section General
variable {n k : ℕ} (I : Instance n k) (m : Fin n → ℝ) (j : Fin k)

lemma topBid_eq_of (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hmax : ∀ i, I.bid m i j ≤ I.bid m w j) : I.topBid m j = I.bid m w j := by
  unfold Instance.topBid
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [hres, Option.toFinset_none, Finset.union_empty, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact hpos
    · exact hmax i
  · apply Finset.le_max'
    simp [hres]

lemma numTop_eq_one (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) : I.numTop m j = 1 := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  unfold Instance.numTop
  rw [hres, htop]
  have : (Finset.univ.filter (fun i => I.bid m i j = I.bid m w j)) = {w} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      exact (hstrict i hne).ne h
    · rintro rfl; rfl
  rw [this]
  simp

lemma item_util_winner (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) :
    I.val w j * I.alloc m w j - I.payment m w j = I.val w j - I.compBid m w j := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  have hnum := numTop_eq_one I m j w hres hpos hstrict
  have ha : I.alloc m w j = 1 := by
    unfold Instance.alloc
    rw [htop, hnum]; simp
  unfold Instance.payment
  rw [ha]; ring

lemma item_util_loser (w i : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) (hi : i ≠ w) :
    I.val i j * I.alloc m i j - I.payment m i j = 0 := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  have ha : I.alloc m i j = 0 := by
    unfold Instance.alloc
    rw [htop, if_neg (hstrict i hi).ne]
  unfold Instance.payment
  rw [ha]; ring

/-- For two bidders, the competing bid faced by `w` is the other bidder's bid (if nonnegative). -/
lemma compBid_two (I : Instance 2 k) (m : Fin 2 → ℝ) (j : Fin k) (w : Fin 2)
    (hres : I.reserve j = none) (hnn : 0 ≤ I.bid m (1 - w) j) :
    I.compBid m w j = I.bid m (1 - w) j := by
  unfold Instance.compBid
  have hE : (Finset.univ.erase w) = {1 - w} := by
    ext i; fin_cases w <;> fin_cases i <;> simp
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [hE, hres, Option.toFinset_none, Finset.union_empty, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hnn
    · exact le_rfl
  · apply Finset.le_max'; simp [hE, hres]

end General

lemma instance9_utility_diag (v : ℝ) (hv : 1 < v) (m : ℝ) (hm : 0 < m) (i : Fin 2) :
    (instance9 v hv).toSystem.utility (fun _ => m) i = v - m := by
  set I := instance9 v hv with hI
  have hres : ∀ j, I.reserve j = none := fun _ => rfl
  have hbid : ∀ a b : Fin 2, I.bid (fun _ => m) a b = m * (if a = b then v else 1) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, Instance.bid, instance9]
  have hval : ∀ a b : Fin 2, I.val a b = (if a = b then v else 1) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, instance9]
  have hstrict : ∀ j : Fin 2, ∀ a, a ≠ j → I.bid (fun _ => m) a j < I.bid (fun _ => m) j j := by
    intro j a ha
    rw [hbid, hbid, if_neg ha, if_pos rfl]; nlinarith
  have hpos : ∀ j : Fin 2, 0 ≤ I.bid (fun _ => m) j j := by
    intro j; rw [hbid, if_pos rfl]; positivity
  unfold System.utility Instance.toSystem
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold Instance.utility
  rw [Fin.sum_univ_two]
  have h1 : ∀ j : Fin 2, I.compBid (fun _ => m) j j = m := by
    intro j
    rw [compBid_two I _ j j (hres j) (by rw [hbid]; split_ifs <;> positivity), hbid]
    fin_cases j <;> simp
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [item_util_winner I _ 0 0 (hres 0) (hpos 0) (hstrict 0),
      item_util_loser I _ 1 1 0 (hres 1) (hpos 1) (hstrict 1) (by decide), h1, hval]
    simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [item_util_loser I _ 0 0 1 (hres 0) (hpos 0) (hstrict 0) (by decide),
      item_util_winner I _ 1 1 (hres 1) (hpos 1) (hstrict 1), h1, hval]
    simp

lemma instanceRicker_utility_diag (k : ℝ) (hk : 1 < k) (m : ℝ) (hm : 0 < m) (i : Fin 2) :
    (instanceRicker k hk).toSystem.utility (fun _ => m) i = 1 - m / k := by
  set I := instanceRicker k hk with hI
  have hk0 : 0 < k := by linarith
  have hres : ∀ j, I.reserve j = none := fun _ => rfl
  have hbid : ∀ a b : Fin 2, I.bid (fun _ => m) a b = m * (if a = b then 1 else 1 / k) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, Instance.bid, instanceRicker]
  have hval : ∀ a b : Fin 2, I.val a b = (if a = b then 1 else 1 / k) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, instanceRicker]
  have hlt : 1 / k < 1 := by rw [div_lt_one hk0]; exact hk
  have hstrict : ∀ j : Fin 2, ∀ a, a ≠ j → I.bid (fun _ => m) a j < I.bid (fun _ => m) j j := by
    intro j a ha
    rw [hbid, hbid, if_neg ha, if_pos rfl]; nlinarith
  have hpos : ∀ j : Fin 2, 0 ≤ I.bid (fun _ => m) j j := by
    intro j; rw [hbid, if_pos rfl]; positivity
  unfold System.utility Instance.toSystem
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold Instance.utility
  rw [Fin.sum_univ_two]
  have h1 : ∀ j : Fin 2, I.compBid (fun _ => m) j j = m / k := by
    intro j
    rw [compBid_two I _ j j (hres j) (by rw [hbid]; split_ifs <;> positivity), hbid]
    fin_cases j <;> simp <;> ring
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [item_util_winner I _ 0 0 (hres 0) (hpos 0) (hstrict 0),
      item_util_loser I _ 1 1 0 (hres 1) (hpos 1) (hstrict 1) (by decide), h1, hval]
    simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [item_util_loser I _ 0 0 1 (hres 0) (hpos 0) (hstrict 0) (by decide),
      item_util_winner I _ 1 1 (hres 1) (hpos 1) (hstrict 1), h1, hval]
    simp

lemma map9_eq (v : ℝ) (hv : 1 < v) (η m : ℝ) (hm : 0 < m) :
    map9 v hv η m = m * Real.exp (η * (v - m)) := by
  unfold map9 System.entropicStep
  rw [instance9_utility_diag v hv m hm]

lemma rickerDiag_eq (k : ℝ) (hk : 1 < k) (η m : ℝ) (hm : 0 < m) :
    rickerDiag k hk η m = m * Real.exp (η * (1 - m / k)) := by
  unfold rickerDiag System.entropicStep
  rw [instanceRicker_utility_diag k hk m hm]

lemma entropicStep9_diag (v : ℝ) (hv : 1 < v) (η m : ℝ) (hm : 0 < m) :
    (instance9 v hv).toSystem.entropicStep η (fun _ => m) = fun _ => map9 v hv η m := by
  funext i
  unfold map9 System.entropicStep
  rw [instance9_utility_diag v hv m hm, instance9_utility_diag v hv m hm]

lemma entropicStepRicker_diag (k : ℝ) (hk : 1 < k) (η m : ℝ) (hm : 0 < m) :
    (instanceRicker k hk).toSystem.entropicStep η (fun _ => m) = fun _ => rickerDiag k hk η m := by
  funext i
  unfold rickerDiag System.entropicStep
  rw [instanceRicker_utility_diag k hk m hm, instanceRicker_utility_diag k hk m hm]

end ChaosAutobid.Diag

open ChaosAutobid in
theorem solution (k : ℝ) (hk : 1 < k) (η : ℝ) (hη : 0 < η) (m : ℝ) (hm : 0 < m) :
    (instanceRicker k hk).toSystem.entropicStep η (fun _ => m) = fun _ => ricker η k m := by
  rw [ChaosAutobid.Diag.entropicStepRicker_diag k hk η m hm]
  funext _
  rw [ChaosAutobid.Diag.rickerDiag_eq k hk η m hm]
  rfl
