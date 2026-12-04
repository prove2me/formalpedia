-- Prove2me | solution 1 for ShrinkingUCB.regret_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:21:10.03672+00:00
-- url     : https://prove2.me/submissions/5ff9952a-8c69-40f1-837c-688e4ebbe38f

import Definitions.hex_59.hex_be.Def_ShrinkingUCB_regret

open ShrinkingUCB

namespace ShrinkingUCBAux

open Matrix

theorem sel_succ {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) :
    (selections I tb α s (k + 1)).sel = (selections I tb α s k).sel ++
        [nextPick I tb α s (selections I tb α s k)] := rfl

theorem sel_enum {d N : ℕ} (I : LinearSemiBandit d N) (tb : TieBreak N) (α : ℝ)
    (s : RunState d N) (k : ℕ) (hk : k ≤ N) :
    (selections I tb α s k).sel.toFinset.card = k ∧
      ∀ h : Fin N → ℝ, ∑ i ∈ (selections I tb α s k).sel.toFinset, h i =
        ∑ m ∈ Finset.Icc 1 k, h (nextPick I tb α s (selections I tb α s (m - 1))) := by
  classical
  induction k with
  | zero =>
    refine ⟨rfl, fun h => ?_⟩
    show ∑ i ∈ ([] : List (Fin N)).toFinset, h i = _
    simp
  | succ k ih =>
    obtain ⟨hc, hsum⟩ := ih (Nat.le_of_succ_le hk)
    have eS := sel_succ I tb α s k
    have hne : (Finset.univ \ (selections I tb α s k).sel.toFinset).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      have hsub : (Finset.univ : Finset (Fin N)) ⊆ (selections I tb α s k).sel.toFinset :=
        Finset.sdiff_eq_empty_iff_subset.mp he
      have := Finset.card_le_card hsub
      rw [hc, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hmem : nextPick I tb α s (selections I tb α s k) ∈
        Finset.univ \ (selections I tb α s k).sel.toFinset := by
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _
        (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b)) hne
      have harg : (argmaxOn (score I α s.A (selections I tb α s k).A (s.A⁻¹ *ᵥ s.b))
          (Finset.univ \ (selections I tb α s k).sel.toFinset)).Nonempty := by
        refine ⟨i, ?_⟩
        unfold argmaxOn
        exact Finset.mem_filter.mpr ⟨hi, hmax⟩
      have h := tb.choose_mem s.hist (selections I tb α s k).sel _ harg
      unfold argmaxOn at h
      exact (Finset.mem_filter.mp h).1
    have hnot : nextPick I tb α s (selections I tb α s k) ∉
        (selections I tb α s k).sel.toFinset := (Finset.mem_sdiff.mp hmem).2
    have hfin : (selections I tb α s (k + 1)).sel.toFinset =
        insert (nextPick I tb α s (selections I tb α s k))
          (selections I tb α s k).sel.toFinset := by
      rw [eS]
      ext a
      simp [or_comm]
    refine ⟨?_, fun h => ?_⟩
    · rw [hfin, Finset.card_insert_of_notMem hnot, hc]
    · rw [hfin, Finset.sum_insert hnot, hsum h, Finset.sum_Icc_succ_top (by omega)]
      simp only [Nat.add_sub_cancel]
      ring

theorem diff_id {N : ℕ} (S O : Finset (Fin N)) (μ : Fin N → ℝ) :
    ∑ i ∈ S, μ i - ∑ i ∈ O, μ i = ∑ i ∈ S \ O, μ i - ∑ i ∈ O \ S, μ i := by
  classical
  have h1 := Finset.sum_filter_add_sum_filter_not S (fun i => i ∈ O) μ
  have h2 := Finset.sum_filter_add_sum_filter_not O (fun i => i ∈ S) μ
  have e1 : S.filter (fun i => ¬ i ∈ O) = S \ O := by
    ext i; simp [Finset.mem_sdiff]
  have e2 : O.filter (fun i => ¬ i ∈ S) = O \ S := by
    ext i; simp [Finset.mem_sdiff]
  have e3 : S.filter (fun i => i ∈ O) = O.filter (fun i => i ∈ S) := by
    ext i; simp [and_comm]
  rw [e1, e3] at h1
  rw [e2] at h2
  linarith

end ShrinkingUCBAux

theorem solution {d N : ℕ} (K T : ℕ) (hKN : K ≤ N) (I : LinearSemiBandit d N) (tb : TieBreak N)
    (α : ℝ) (o : OutcomeTable N) (Sstar : Finset (Fin N)) (hS : Sstar.card = K)
    (f : ℕ → Fin N → Fin N)
    (hf : ∀ t ∈ Finset.Icc 1 T, Set.BijOn (f t) (↑(offered I tb α K o t \ Sstar))
      (↑(Sstar \ offered I tb α K o t))) :
    (∀ t ∈ Finset.Icc 1 T, ∑ i ∈ Sstar, I.μ i - ∑ i ∈ offered I tb α K o t, I.μ i =
        ∑ i ∈ Sstar \ offered I tb α K o t, I.μ i -
          ∑ i ∈ offered I tb α K o t \ Sstar, I.μ i) ∧
      regret I tb α K Sstar T o = ∑ t ∈ Finset.Icc 1 T, ∑ k ∈ Finset.Icc 1 K,
        if pick I tb α K o t k ∉ Sstar then
          I.μ (f t (pick I tb α K o t k)) - I.μ (pick I tb α K o t k) else 0 := by
  classical
  open ShrinkingUCBAux in
  refine ⟨fun t _ => diff_id _ _ _, ?_⟩
  unfold regret
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [diff_id]
  have henum := (sel_enum I tb α (runState I tb α K o (t - 1)) K hKN).2
    (fun i => if i ∉ Sstar then I.μ (f t i) - I.μ i else 0)
  refine Eq.trans ?_ henum
  have hO : (selections I tb α (runState I tb α K o (t - 1)) K).sel.toFinset =
      offered I tb α K o t := rfl
  rw [hO, ← Finset.sum_filter]
  have e2 : (offered I tb α K o t).filter (fun i => i ∉ Sstar) = offered I tb α K o t \ Sstar := by
    ext i; simp [Finset.mem_sdiff]
  rw [e2, Finset.sum_sub_distrib]
  congr 1
  have himg : (offered I tb α K o t \ Sstar).image (f t) = Sstar \ offered I tb α K o t := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact (hf t ht).image_eq
  rw [← himg, Finset.sum_image]
  exact fun x hx y hy hxy => (hf t ht).injOn hx hy hxy
