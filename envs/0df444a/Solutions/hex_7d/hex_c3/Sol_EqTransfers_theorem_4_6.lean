-- Prove2me | solution 1 for EqTransfers.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:53:11.868025+00:00
-- url     : https://prove2.me/submissions/0bfa876e-8541-461d-8a59-cd649d8eb0ab

import Definitions.hex_60.hex_c6.Def_EqTransfers_AugmentedGame
open Finset EqTransfers
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]

private noncomputable def cut (p : Fin N → Fin N → ℝ) (i : Fin N) (v : Fin N → ℝ) :=
  (univ.erase i).filter (fun j => v j < p i j)

private theorem pure_ok {α : Type*} [Fintype α] [DecidableEq α] (c : α) :
    AGT.IsLottery (pureLottery c) := by
  constructor
  · intro a; simp [pureLottery]; split <;> norm_num
  · simp [pureLottery]

private theorem completion (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (p : Fin N → Fin N → ℝ) (hπ : AGT.IsMixedProfile π) :
    ∃ cont, IsSection43Completion u π p cont := by
  classical
  have hmin (i : Fin N) (v : Fin N → ℝ) := univ.exists_min_image
    (fun b : ∀ j, S j => AGT.expectedPayoff u (devProfile π (cut p i v) b) i) univ_nonempty
  choose b _ hb using hmin
  let play := fun (q : Fin N → Fin N → ℝ) =>
    if h : ∃ i, q i ≠ p i then
      devProfile π (cut p h.choose (q h.choose)) (b h.choose (q h.choose))
    else π
  refine ⟨fun k q => play q k, ?_, ?_⟩
  · intro k q
    dsimp only [play]
    split
    · unfold devProfile; split
      · exact pure_ok _
      · exact hπ _
    · exact hπ _
  · intro i v hv
    refine ⟨b i v, fun b' => hb i v b' (mem_univ _), ?_⟩
    intro k
    by_cases hv' : v = p i
    · subst v
      simp [play, cut, devProfile]
    · have he : ∃ j, Function.update p i v j ≠ p j :=
        ⟨i, by simpa using hv'⟩
      have hi : he.choose = i := by
        by_contra hn
        exact he.choose_spec (Function.update_of_ne hn ..)
      simp [play, dif_pos he, hi, cut]

private theorem mixed_gain (u : Fin N → (∀ i, S i) → ℝ) (π : ∀ i, S i → ℝ)
    (i : Fin N) (τ : S i → ℝ) (ht : AGT.IsLottery τ) (B : ℝ)
    (h : ∀ c, AGT.expectedPayoff u (unilDev π i c) i ≤ B) :
    AGT.expectedPayoff u (Function.update π i τ) i ≤ B := by
  classical
  let w := fun a : ∀ j, S j => (∏ j ∈ univ.erase i, π j (a j)) * u i a
  have factor (s : S i → ℝ) :
      AGT.expectedPayoff u (Function.update π i s) i = ∑ a, s (a i) * w a := by
    apply sum_congr rfl; intro a _
    unfold AGT.profileProb
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, mul_assoc]
    congr 2
    apply prod_congr rfl; intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  calc
    _ = ∑ c, τ c * AGT.expectedPayoff u (unilDev π i c) i := by
      simp_rw [unilDev, factor, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro a _
      simp [pureLottery, mul_ite, ite_mul, eq_comm]
    _ ≤ ∑ c, τ c * B := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (ht.1 c)
    _ = B := by rw [← sum_mul, ht.2, one_mul]

theorem solution (u : Fin N → (∀ i, S i) → ℝ) (hU : IsUnitGame u)
    (π : ∀ i, S i → ℝ) (p : Fin N → Fin N → ℝ) (h : IsSETE u π p) :
    (∃ cont : ∀ i, (Fin N → Fin N → ℝ) → S i → ℝ, IsSection43Completion u π p cont) ∧
      ∀ cont : ∀ i, (Fin N → Fin N → ℝ) → S i → ℝ,
        IsSection43Completion u π p cont → IsAgentNormalFormNE u π p cont := by
  classical
  refine ⟨completion u π p h.1, ?_⟩
  intro cont hc
  have valid (i : Fin N) : IsStage1Choice i (p i) := fun j hj => h.2.1 i j hj.symm
  have onpath : stage2Play cont p = π := by
    funext i
    obtain ⟨b, _, he⟩ := hc.2 i (p i) (valid i)
    simpa [stage2Play, devProfile] using he i
  refine ⟨valid, hc.1, ?_, ?_⟩
  · intro i v hv
    let T := cut p i v
    let q := Function.update p i v
    obtain ⟨b, hmin, he⟩ := hc.2 i v hv
    let σ := devProfile π T b
    have hs : stage2Play cont q = σ := funext he
    have hsub : T ⊆ univ.erase i := filter_subset ..
    have hi : σ i = π i := if_neg (fun hi => (mem_erase.mp (hsub hi)).1 rfl)
    have hcompat := h.2.2.2 i T hsub
    have hm : AGT.expectedPayoff u σ i ≤ jointDevMin u π i T :=
      (le_inf'_iff _ _).mpr (fun j _ => hmin j)
    have hout : ∑ j ∈ univ.erase i, p i j ≤
        (∑ j ∈ T, p i j) + ∑ j ∈ univ.erase i, (if σ j = π j then v j else 0) := by
      rw [show (∑ j ∈ T, p i j) = ∑ j ∈ univ.erase i, (if v j < p i j then p i j else 0)
        from sum_filter .., ← sum_add_distrib]
      apply sum_le_sum; intro j hj
      by_cases hj' : v j < p i j
      · simp only [if_pos hj', le_add_iff_nonneg_right]
        split <;> simp [hv j (mem_erase.mp hj).1]
      · have hn : j ∉ T := by simp [T, cut, hj']
        have hsj : σ j = π j := if_neg hn
        simpa [hj', hsj] using le_of_not_gt hj'
    rw [onpath, hs]
    simp only [augPayoff, hi, if_true]
    have hin : ∑ j ∈ univ.erase i, q j i = ∑ j ∈ univ.erase i, p j i := by
      apply sum_congr rfl; intro j hj; simp only [q, Function.update_of_ne (mem_erase.mp hj).1]
    simp only [hin, q, Function.update_self]
    linarith
  · intro i hist τ ht
    rw [onpath]
    let d := Function.update (cont i) hist τ p
    have hs : stage2Play (Function.update cont i (Function.update (cont i) hist τ)) p =
        Function.update π i d := by
      funext j
      by_cases hj : j = i
      · subst j; simp [stage2Play, d]
      · simpa [stage2Play, Function.update_of_ne hj] using congrFun onpath j
    rw [hs]
    by_cases hd : d = π i
    · simp [hd]
    have hok : AGT.IsLottery d := by
      by_cases hh : p = hist
      · simpa [d, hh] using ht
      · simpa [d, Function.update_of_ne hh] using hc.1 i p
    have hb := mixed_gain u π i d hok _ (h.2.2.1 i)
    have hout : ∑ j ∈ univ.erase i, (if Function.update π i d j = π j then p i j else 0) =
        ∑ j ∈ univ.erase i, p i j := by
      apply sum_congr rfl; intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]
    simp only [augPayoff, hout, Function.update_self, if_neg hd, if_true, sum_const_zero, add_zero]
    linarith
