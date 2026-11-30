-- Prove2me | solution 1 for MetricTSPSublinear.tsp_restrict_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:55:08.470263+00:00
-- url     : https://prove2.me/submissions/36a78e35-0d17-40c0-ab4a-94985d1f9637

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

theorem solution {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (hι : Function.Injective ι) :
    MetricTSP.tspOpt (fun i j => d (ι i) (ι j)) ≤ MetricTSP.tspOpt d := by
  classical
  have hnn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (ι ⟨0, hm⟩).isLt
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  set dι : Fin (k + 1) → Fin (k + 1) → ℝ := fun i j => d (ι i) (ι j) with hdι
  unfold MetricTSP.tspOpt
  refine le_csInf ⟨_, Equiv.refl _, rfl⟩ ?_
  rintro t ⟨π, rfl⟩
  -- the walk along π, indexed by ℕ
  set a : ℕ → Fin (N + 1) := fun t => π ⟨t % (N + 1), Nat.mod_lt _ (by omega)⟩ with ha
  set w : ℕ → ℝ := fun t => d (a t) (a (t + 1)) with hw
  have hchain : ∀ s L, d (a s) (a (s + L)) ≤ ∑ t ∈ Finset.Ico s (s + L), w t := by
    intro s L
    induction L with
    | zero => simp [(hd.1 _ _).2 rfl]
    | succ L ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      exact (hd.2.2 _ (a (s + L)) _).trans (by simp only [hw]; linarith)
  have hper : ∀ t, w (t + (N + 1)) = w t := by
    have ha_per : ∀ t, a (t + (N + 1)) = a t := by
      intro t; simp only [ha]; congr 1; ext; simp
    intro t
    simp only [hw]
    rw [show t + (N + 1) + 1 = (t + 1) + (N + 1) by ring, ha_per, ha_per]
  have hpsum : ∀ s, ∑ t ∈ Finset.Ico s (s + (N + 1)), w t = ∑ t ∈ Finset.range (N + 1), w t := by
    intro s
    induction s with
    | zero => rw [Finset.range_eq_Ico, zero_add]
    | succ s ih =>
      have h1 := Finset.sum_Ico_succ_top (f := w) (show s ≤ s + (N + 1) by omega)
      have h2 := Finset.sum_eq_sum_Ico_succ_bot (f := w) (show s < s + (N + 1) + 1 by omega)
      rw [show s + 1 + (N + 1) = s + (N + 1) + 1 by ring]
      rw [hper s] at h1
      linarith
  have htour : MetricTSP.tourCost d π = ∑ t ∈ Finset.range (N + 1), w t := by
    unfold MetricTSP.tourCost
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hw, ha]
    congr 2
    · ext; simp [Nat.mod_eq_of_lt i.isLt]
    · ext; rw [finRotate_apply, Fin.val_add]
      simp [Nat.add_mod_mod]
  -- positions of the sub-instance along the tour
  set P : Finset (Fin (N + 1)) :=
    (Finset.univ.map ⟨ι, hι⟩).map π.symm.toEmbedding with hP
  have hPcard : P.card = k + 1 := by simp [hP]
  set q := P.orderEmbOfFin hPcard with hq
  have hqmem : ∀ j, ∃ j', ι j' = π (q j) := by
    intro j
    have hmem : q j ∈ P := Finset.orderEmbOfFin_mem P hPcard j
    obtain ⟨x, hx, hxq⟩ := Finset.mem_map.mp hmem
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨j', by rw [← hxq]; simp⟩
  choose g hg using hqmem
  have hginj : Function.Injective g := by
    intro x y hxy
    have : π (q x) = π (q y) := by rw [← hg x, ← hg y, hxy]
    exact q.injective (π.injective this)
  set σ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hσ : ∀ j, ι (σ j) = π (q j) := fun j => hg j
  set Q : ℕ → ℕ := fun j => if h : j < k + 1 then (q ⟨j, h⟩ : ℕ) else (q ⟨0, by omega⟩ : ℕ) + (N + 1)
    with hQ
  have hQlt : ∀ j (h : j < k + 1), Q j = (q ⟨j, h⟩ : ℕ) := fun j h => by simp only [hQ]; rw [dif_pos h]
  have hQm : Q (k + 1) = (q ⟨0, by omega⟩ : ℕ) + (N + 1) := by simp [hQ]
  have hqmono : ∀ i j : Fin (k + 1), i ≤ j → (q i : ℕ) ≤ q j := fun i j h => q.monotone h
  have hQstep : ∀ j < k + 1, Q j ≤ Q (j + 1) := by
    intro j hj
    rw [hQlt j hj]
    by_cases hj1 : j + 1 < k + 1
    · rw [hQlt (j + 1) hj1]; exact hqmono _ _ (by simp [Fin.le_iff_val_le_val])
    · have : j + 1 = k + 1 := by omega
      rw [this, hQm]; have := (q ⟨j, hj⟩).isLt; omega
  have hQ0 : ∀ j ≤ k + 1, Q 0 ≤ Q j := by
    intro j hj
    rw [hQlt 0 (by omega)]
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · rw [hQlt j h]; exact hqmono _ _ (by simp [Fin.le_iff_val_le_val])
    · rw [show j = k + 1 by omega, hQm]; omega
  have haq : ∀ j : Fin (k + 1), a (q j) = π (q j) := by
    intro j; simp only [ha]; congr 1; ext; simp [Nat.mod_eq_of_lt (q j).isLt]
  have hedge : ∀ j : Fin (k + 1), dι (σ j) (σ (finRotate (k + 1) j)) =
      d (a (Q j)) (a (Q (j + 1))) := by
    intro j
    simp only [hdι, hσ]
    rw [hQlt j j.isLt, haq]
    congr 1
    by_cases hj : j = Fin.last k
    · subst hj
      rw [finRotate_last, show (Fin.last k : ℕ) + 1 = k + 1 by simp, hQm]
      simp only [ha]; congr 1; ext; simp [Nat.mod_eq_of_lt (q 0).isLt]
    · have hv := coe_finRotate_of_ne_last hj
      have hlt : (j : ℕ) + 1 < k + 1 := by rw [← hv]; exact (finRotate (k + 1) j).isLt
      rw [hQlt _ hlt]
      have : finRotate (k + 1) j = ⟨(j : ℕ) + 1, hlt⟩ := Fin.ext hv
      rw [this, haq]
  set F : ℕ → ℝ := fun j => ∑ t ∈ Finset.Ico (Q j) (Q (j + 1)), w t with hF
  have htele : ∀ j ≤ k + 1, ∑ i ∈ Finset.range j, F i = ∑ t ∈ Finset.Ico (Q 0) (Q j), w t := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ, ih (by omega), hF]
      exact Finset.sum_Ico_consecutive w (hQ0 j (by omega)) (hQstep j (by omega))
  have hcost : MetricTSP.tourCost dι σ ≤ MetricTSP.tourCost d π := by
    unfold MetricTSP.tourCost
    calc ∑ j, dι (σ j) (σ (finRotate (k + 1) j))
        ≤ ∑ j : Fin (k + 1), F j := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hedge]
          have hle := hQstep j j.isLt
          have := hchain (Q j) (Q (j + 1) - Q j)
          rwa [Nat.add_sub_cancel' hle] at this
      _ = ∑ t ∈ Finset.Ico (Q 0) (Q (k + 1)), w t := by
          rw [Fin.sum_univ_eq_sum_range (fun j => F j), htele _ le_rfl]
      _ = ∑ t ∈ Finset.range (N + 1), w t := by
          rw [hQm, hQlt 0 (by omega)]; exact hpsum _
      _ = ∑ i, d (π i) (π (finRotate (N + 1) i)) := by rw [← htour]; rfl
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨σ, rfl⟩) hcost
  rintro t ⟨τ, rfl⟩
  exact Finset.sum_nonneg (fun i _ => hnn _ _)
