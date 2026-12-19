-- Prove2me | solution 1 for LipStableCA.observation_5_10
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:58.077855+00:00
-- url     : https://prove2.me/submissions/b5450f3c-e346-46f3-89f9-ed7cf7eed64f

import Definitions.hex_d2.hex_31.Def_LipStableCA_randomBlock
open ComplementFreeCA.CFRounding

open LipStableCA

private theorem first_spec {α : Type*} (ord : LinearOrder α) (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : firstMaximizerOn ord s hs f ∈ s ∧
    (∀ b ∈ s, f b ≤ f (firstMaximizerOn ord s hs f)) ∧
    (∀ b ∈ s, (∀ c ∈ s, f c ≤ f b) → ord.le (firstMaximizerOn ord s hs f) b) := by
  classical
  letI := ord
  let D := s.filter fun a => ∀ b ∈ s, f b ≤ f a
  have hd : D.Nonempty := by
    obtain ⟨a,ha,hh⟩ := Finset.exists_max_image s f hs
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩⟩
  have hx := Finset.mem_filter.mp (D.min'_mem hd)
  refine ⟨hx.1,hx.2,?_⟩
  intro b hb hh
  exact D.min'_le b (Finset.mem_filter.mpr ⟨hb,hh⟩)

private theorem winner_spec {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v : Fin n → ℝ) :
    winnerSet ord Q J τ z v ∈ feasibleFamily Q J ∧
    ∀ I ∈ feasibleFamily Q J, weightedValue τ z v I ≤ weightedValue τ z v (winnerSet ord Q J τ z v) := by
  have h := first_spec ord (feasibleFamily Q J) ⟨∅,empty_mem_feasibleFamily Q J⟩ (weightedValue τ z v)
  exact ⟨h.1,h.2.1⟩

private theorem tau_pos {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) : 0 < tauOf ϵ := by
  have h := Real.log_neg (by linarith : 0 < 1-ϵ) (by linarith)
  unfold tauOf
  linarith

private theorem weighted_guarantee {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1)
    (z : Fin n → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (I : Finset (Fin n)) (hI : I ∈ feasibleFamily Q J) :
    (1-ϵ) * ∑ i ∈ I, v i ≤ ∑ i ∈ winnerSet ord Q J (tauOf ϵ) z v, v i := by
  let τ := tauOf ϵ
  have ht : 0 < τ := tau_pos h0 h1
  have he : Real.exp τ * (1-ϵ) = Real.exp (-τ) := by
    conv_lhs => rhs; rw [← Real.exp_log (by linarith : 0 < 1-ϵ)]
    rw [← Real.exp_add]
    congr 1
    unfold τ tauOf; ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos τ)
  rw [← mul_assoc,he,Finset.mul_sum,Finset.mul_sum]
  have hw := (winner_spec ord Q J τ z v).2 I hI
  apply le_trans _ (le_trans hw _)
  · apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (hv i)
    exact Real.exp_le_exp.mpr (by nlinarith [(hz i).1])
  · apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (hv i)
    exact Real.exp_le_exp.mpr (by nlinarith [(hz i).2])

private theorem rb_rule {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (v : Profile n m)
    (ω : BlockSeed n m) (i : Fin n) :
    ((randomBlock ord).alloc v ω).1 i =
      if (blockOffer ω i).Nonempty ∧ i ∈ blockWinners ord v ω i then blockOffer ω i else ∅ := by
  classical
  let A := fun h => if (blockOffer ω h).Nonempty ∧ h ∈ blockWinners ord v ω h then blockOffer ω h else ∅
  have ha : IsAllocation A := by
    intro a b hab
    unfold A
    split_ifs
    · next hx hy =>
        by_cases he : bidderBlock ω a = bidderBlock ω b
        · have hwin : blockWinners ord v ω a = blockWinners ord v ω b := by
            simp only [blockWinners, blockParticipants, blockOffer, he]
          have h := (winner_spec ord (fun _ => blockOffer ω a) (blockParticipants ω a)
            (tauOf (1/2)) ω.2.2 (fun j => v j (blockOffer ω a))).1
          have hdis := (Finset.mem_filter.mp h).2 a hx.2 b (by change b ∈ blockWinners ord v ω a; rw [hwin]; exact hy.2) hab
          have hq : blockOffer ω b = blockOffer ω a := by simp only [blockOffer,he]
          rw [hq]
          exact hdis
        · apply Finset.disjoint_left.mpr
          intro j hj hj'
          exact he ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj').2)
    all_goals simp
  change (toAlloc A).1 i = A i
  have he : toAlloc A = ⟨A,ha⟩ := by
    change (if h : IsAllocation A then (⟨A,h⟩ : Alloc n m) else Alloc.empty n m) = _
    exact dif_pos ha
  rw [he]

theorem solution {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Finset (Fin n))) (v : Profile n m)
    (hv : IsProfile v) (ω : BlockSeed n m) (hω : ∀ i, ω.2.2 i ∈ Set.Icc (-1 : ℝ) 1) :
    1 / 2 * ∑ b ∈ Finset.range (blockCount ω), blockValue v ω b ≤
      welfare v ((randomBlock ord : Mechanism n m (BlockSeed n m)).alloc v ω).1 := by
  let R := (randomBlock ord : Mechanism n m (BlockSeed n m)).alloc v ω
  let f := fun i => v i (R.1 i)
  have hnn : ∀ i B, 0 ≤ v i B := by
    intro i B
    have h := (hv i).2 ∅ B (Finset.empty_subset _)
    rwa [(hv i).1] at h
  have ht : ∀ b, 1/2 * blockValue v ω b ≤ ∑ i, if bidderBlock ω i = b then f i else 0 := by
    intro b
    unfold blockValue
    split
    · next h =>
        let J := Finset.univ.filter fun i => bidderBlock ω i = b
        let Q := fun _ : Fin n => itemBlock ω b
        let V := fun i => v i (itemBlock ω b)
        let W := winnerSet ord Q J (tauOf (1/2)) ω.2.2 V
        obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image J V h.2
        have he : J.sup' h.2 V = V a := le_antisymm (by apply Finset.sup'_le; exact hmax) (Finset.le_sup' V ha)
        have hfeas : {a} ∈ feasibleFamily Q J := by simp [feasibleFamily,ha]
        have hw : 1/2 * V a ≤ ∑ i ∈ W, V i := by
          simpa only [Finset.sum_singleton,show (1:ℝ)-1/2=1/2 by norm_num] using
            weighted_guarantee ord Q J (show (0 : ℝ)<1/2 by norm_num) (by norm_num) ω.2.2 hω V (fun i => hnn i _) _ hfeas
        change 1/2 * J.sup' h.2 V ≤ _
        rw [he,← Finset.sum_filter]
        apply hw.trans
        have hs : W ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp (winner_spec ord Q J (tauOf (1/2)) ω.2.2 V).1).1
        apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hs (fun i _ _ => hnn i _))
        apply Finset.sum_le_sum
        intro i hi
        have hb := (Finset.mem_filter.mp (hs hi)).2
        have ho : blockOffer ω i = itemBlock ω b := by rw [blockOffer,hb]
        have hj : blockParticipants ω i = J := by rw [blockParticipants,hb]
        have hwin : i ∈ blockWinners ord v ω i := by rw [blockWinners,ho,hj]; exact hi
        unfold f R
        rw [rb_rule,if_pos ⟨by rw [ho]; exact h.1,hwin⟩,ho]
    · rw [mul_zero]
      apply Finset.sum_nonneg; intro i _
      split; exact hnn _ _; exact le_rfl
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun b _ => ht b))
  rw [Finset.sum_comm]
  have hi : ∀ i, bidderBlock ω i < blockCount ω := fun i => Nat.mod_lt _ (by unfold blockCount; positivity)
  simp only [Finset.sum_ite_eq,Finset.mem_range,hi,if_true]
  exact le_rfl
