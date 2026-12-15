-- Prove2me | solution 1 for MultiLayerCake.LongKnives.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:32:47.31447+00:00
-- url     : https://prove2.me/submissions/c65afd4f-1143-47b2-a0f6-0d9bf443accd

import Mathlib

set_option autoImplicit false

theorem solution {N q : ℕ} (a : Fin q → ℝ) (ha : ∀ j, 0 ≤ a j) (hsum : ∑ j, a j = N)
    (E : Set (Fin N × Fin q)) (w : Fin N → Fin q → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hwE : ∀ i j, (i, j) ∉ E → w i j = 0)
    (hrow : ∀ i, ∑ j, w i j = 1) (hcol : ∀ j, ∑ i, w i j = a j) (jStar : Fin q) :
    ∃ π : Fin (N + 1) → Fin q, π (Fin.last N) = jStar ∧ (∀ i : Fin N, (i, π i.castSucc) ∈ E) ∧
      (Finset.univ.filter (fun i => π i = jStar)).card = ⌊a jStar⌋₊ + 1 ∧
      ∀ j, j ≠ jStar → ((Finset.univ.filter (fun i => π i = j)).card = ⌊a j⌋₊ ∨
        (Finset.univ.filter (fun i => π i = j)).card = ⌈a j⌉₊) := by
  classical
  let cap : Fin q → ℕ := fun j => if j = jStar then ⌊a j⌋₊ else ⌈a j⌉₊
  have hcap_ge : ∀ j, j ≠ jStar → a j ≤ cap j := by
    intro j hj; simp only [cap, if_neg hj]; exact Nat.le_ceil _
  have hfl_le : ∀ j, ⌊a j⌋₊ ≤ cap j := by
    intro j; by_cases hj : j = jStar
    · simp [cap, hj]
    · simp only [cap, if_neg hj]; exact Nat.floor_le_ceil _
  have hcap_le : ∀ j, cap j ≤ ⌊a j⌋₊ + 1 := by
    intro j; by_cases hj : j = jStar
    · simp [cap, hj]
    · simp only [cap, if_neg hj]; exact Nat.ceil_le_floor_add_one _
  have hsumcap : ∀ J : Finset (Fin q), (∑ j ∈ J, a j) < ∑ j ∈ J, (cap j : ℝ) + 1 := by
    intro J
    have h1 : ∑ j ∈ J, (a j - cap j) ≤ ∑ j ∈ J, (if j = jStar then a j - cap j else 0) :=
      Finset.sum_le_sum (fun j _ => by
        by_cases hj : j = jStar
        · simp [hj]
        · simp only [if_neg hj]; exact sub_nonpos.2 (hcap_ge j hj))
    have hnn : a jStar - cap jStar ≥ 0 := by
      simp only [cap, if_pos rfl]; exact sub_nonneg.2 (Nat.floor_le (ha _))
    have h2 : ∑ j ∈ J, (if j = jStar then a j - cap j else 0) ≤
        ∑ j, (if j = jStar then a j - cap j else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => by
        by_cases hj : j = jStar
        · subst hj; simpa using hnn
        · simp [hj])
    have h3 : ∑ j, (if j = jStar then a j - cap j else 0) = a jStar - cap jStar := by
      simp [Finset.sum_ite_eq']
    have h4 : a jStar - cap jStar < 1 := by
      simp only [cap, if_pos rfl]; linarith [Nat.lt_floor_add_one (a jStar)]
    rw [Finset.sum_sub_distrib] at h1
    linarith
  have hmass : ∀ (Xr : Finset (Fin N)) (J : Finset (Fin q)),
      (∀ i ∈ Xr, ∀ j, j ∉ J → w i j = 0) → (Xr.card : ℝ) ≤ ∑ j ∈ J, a j := by
    intro Xr J hX
    calc (Xr.card : ℝ) = ∑ i ∈ Xr, ∑ j, w i j := by
          rw [Finset.card_eq_sum_ones]; push_cast
          exact Finset.sum_congr rfl (fun i _ => (hrow i).symm)
      _ = ∑ i ∈ Xr, ∑ j ∈ J, w i j := by
          apply Finset.sum_congr rfl
          intro i hi
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj; exact hX i hi j hj
      _ ≤ ∑ i, ∑ j ∈ J, w i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => Finset.sum_nonneg (fun j _ => hw i j))
      _ = ∑ j ∈ J, ∑ i, w i j := Finset.sum_comm
      _ = ∑ j ∈ J, a j := Finset.sum_congr rfl (fun j _ => hcol j)
  -- slots
  let Slot := Σ j : Fin q, Fin (cap j)
  have hcardSlot : Fintype.card Slot = ∑ j, cap j := by simp [Slot, Fintype.card_sigma]
  have hSlotN : N ≤ Fintype.card Slot := by
    have := hsumcap Finset.univ
    rw [hsum, hcardSlot] at *
    have h' : (N : ℝ) < ((∑ j, cap j : ℕ) : ℝ) + 1 := by push_cast; exact this
    have : N < (∑ j, cap j) + 1 := by exact_mod_cast h'
    omega
  let D : ℕ := Fintype.card Slot - N
  let t : Fin N ⊕ Fin D → Finset Slot := fun x =>
    match x with
    | Sum.inl i => Finset.univ.filter (fun s : Slot => 0 < w i s.1)
    | Sum.inr _ => Finset.univ.filter (fun s : Slot => ⌊a s.1⌋₊ ≤ s.2.val)
  have hall : ∀ X : Finset (Fin N ⊕ Fin D), X.card ≤ (X.biUnion t).card := by
    intro X
    let Xr := X.toLeft
    let Xd := X.toRight
    have hX : X.card = Xr.card + Xd.card := (Finset.card_toLeft_add_card_toRight).symm
    let J : Finset (Fin q) := Finset.univ.filter (fun j => ∃ i ∈ Xr, 0 < w i j)
    have hzero : ∀ i ∈ Xr, ∀ j, j ∉ J → w i j = 0 := by
      intro i hi j hj
      have : ¬ 0 < w i j := fun h => hj (by simp [J]; exact ⟨i, hi, h⟩)
      exact le_antisymm (not_lt.1 this) (hw i j)
    have hmassJ := hmass Xr J hzero
    have hSJ : ∀ s : Slot, s.1 ∈ J → s ∈ X.biUnion t := by
      intro s hs
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨i, hi, hwi⟩ := hs
      rw [Finset.mem_biUnion]
      refine ⟨Sum.inl i, by simpa [Xr] using hi, ?_⟩
      simp [t, hwi]
    by_cases hXd : Xd = ∅
    · rw [hX, hXd]
      simp only [Finset.card_empty, add_zero]
      have hsub : (Finset.univ.filter (fun s : Slot => s.1 ∈ J)) ⊆ X.biUnion t := by
        intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; exact hSJ s hs
      refine le_trans ?_ (Finset.card_le_card hsub)
      have hc : (Finset.univ.filter (fun s : Slot => s.1 ∈ J)) = J.sigma (fun j => Finset.univ) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.mem_sigma]; simp
      rw [hc, Finset.card_sigma]
      simp only [Finset.card_univ, Fintype.card_fin]
      have h1 := hsumcap J
      have h2 : (Xr.card : ℝ) < ((∑ j ∈ J, cap j : ℕ) : ℝ) + 1 := by push_cast; linarith
      have : Xr.card < (∑ j ∈ J, cap j) + 1 := by exact_mod_cast h2
      omega
    · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.2 hXd
      let F : Finset Slot := (Jᶜ).sigma (fun j => Finset.univ.filter (fun k : Fin (cap j) => k.val < ⌊a j⌋₊))
      have hFsub : Fᶜ ⊆ X.biUnion t := by
        intro s hs
        have hs' : s.1 ∈ Jᶜ → ⌊a s.1⌋₊ ≤ s.2.val := by
          intro h
          by_contra hlt
          apply (Finset.mem_compl.1 hs)
          rw [Finset.mem_sigma]
          exact ⟨h, by simpa using not_le.1 hlt⟩
        by_cases hsJ : s.1 ∈ J
        · exact hSJ s hsJ
        · rw [Finset.mem_biUnion]
          refine ⟨Sum.inr d, by simpa [Xd] using hd, ?_⟩
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hs' (by simpa using hsJ)
      have hFcard : F.card ≤ ∑ j ∈ Jᶜ, ⌊a j⌋₊ := by
        show (Jᶜ.sigma (fun j => Finset.univ.filter (fun k : Fin (cap j) => k.val < ⌊a j⌋₊))).card ≤ _
        rw [Finset.card_sigma]
        apply Finset.sum_le_sum
        intro j _
        calc (Finset.univ.filter (fun k : Fin (cap j) => k.val < ⌊a j⌋₊)).card
            ≤ (Finset.range ⌊a j⌋₊).card := by
              apply Finset.card_le_card_of_injOn (fun k => k.val)
              · intro k hk; simpa using hk
              · intro k _ k' _ h; exact Fin.ext h
          _ = _ := Finset.card_range _
      have hcompl : Fᶜ.card = Fintype.card Slot - F.card := by
        rw [Finset.card_compl]
      have hXdD : Xd.card ≤ D := by
        calc Xd.card ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = D := by simp
      have hreal : (Xr.card : ℝ) + ∑ j ∈ Jᶜ, (⌊a j⌋₊ : ℝ) ≤ N := by
        have h1 : ∑ j ∈ Jᶜ, (⌊a j⌋₊ : ℝ) ≤ ∑ j ∈ Jᶜ, a j :=
          Finset.sum_le_sum (fun j _ => Nat.floor_le (ha j))
        have h2 : ∑ j ∈ Jᶜ, a j + ∑ j ∈ J, a j = N := by
          rw [add_comm, Finset.sum_add_sum_compl, hsum]
        linarith
      have hnat : Xr.card + ∑ j ∈ Jᶜ, ⌊a j⌋₊ ≤ N := by exact_mod_cast hreal
      have hFle : F.card ≤ Fintype.card Slot := Finset.card_le_univ F
      have := Finset.card_le_card hFsub
      rw [hX]
      omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hcardAg : Fintype.card (Fin N ⊕ Fin D) = Fintype.card Slot := by
    simp only [Fintype.card_sum, Fintype.card_fin, D]; omega
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, hcardAg⟩
  -- the real agents' columns
  let σ : Fin N → Fin q := fun i => (f (Sum.inl i)).1
  have hσE : ∀ i, (i, σ i) ∈ E := by
    intro i
    by_contra hnot
    have h0 := hwE i (σ i) hnot
    have := hft (Sum.inl i)
    simp [t] at this
    linarith
  -- full slots are hit by real agents
  have hfull : ∀ (j : Fin q) (k : Fin (cap j)), k.val < ⌊a j⌋₊ → ∃ i : Fin N, f (Sum.inl i) = ⟨j, k⟩ := by
    intro j k hk
    obtain ⟨x, hx⟩ := hfbij.2 ⟨j, k⟩
    cases x with
    | inl i => exact ⟨i, hx⟩
    | inr d' =>
      exfalso
      have := hft (Sum.inr d')
      rw [hx] at this
      simp [t] at this
      omega
  have hload_ge : ∀ j, ⌊a j⌋₊ ≤ (Finset.univ.filter (fun i : Fin N => σ i = j)).card := by
    intro j
    have : ∀ k : Fin ⌊a j⌋₊, ∃ i : Fin N, f (Sum.inl i) = ⟨j, ⟨k.val, lt_of_lt_of_le k.2 (hfl_le j)⟩⟩ :=
      fun k => hfull j _ k.2
    choose g hg using this
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin ⌊a j⌋₊)))
      (t := Finset.univ.filter (fun i : Fin N => σ i = j)) g
      (by intro k _; simp [σ, hg k]) (by
        intro k _ k' _ h
        have h1 := hg k; have h2 := hg k'
        rw [h] at h1
        have := h1.symm.trans h2
        exact Fin.ext (congrArg (fun s : Slot => s.2.val) this))
    simpa using this
  have hload_le : ∀ j, (Finset.univ.filter (fun i : Fin N => σ i = j)).card ≤ cap j := by
    intro j
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun i : Fin N => σ i = j))
      (t := Finset.range (cap j)) (fun i => (f (Sum.inl i)).2.val)
      (by
        intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
        simp only [Finset.coe_range, Set.mem_Iio]
        have h2 := (f (Sum.inl i)).2.2
        have : cap (f (Sum.inl i)).1 = cap j := by rw [show (f (Sum.inl i)).1 = j from hi]
        omega)
      (by
        intro i hi i' hi' h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hi'
        apply Sum.inl_injective
        apply hfinj
        have hs : (f (Sum.inl i)).1 = (f (Sum.inl i')).1 := by
          have h1 : (f (Sum.inl i)).1 = j := hi
          have h2 : (f (Sum.inl i')).1 = j := hi'
          rw [h1, h2]
        apply Sigma.ext hs
        rw [Fin.heq_ext_iff (by rw [hs])]
        exact h)
    simpa using this
  have hload_star : (Finset.univ.filter (fun i : Fin N => σ i = jStar)).card = ⌊a jStar⌋₊ := by
    have h1 := hload_le jStar
    have h2 := hload_ge jStar
    have : cap jStar = ⌊a jStar⌋₊ := by simp [cap]
    omega
  let π : Fin (N + 1) → Fin q := fun i => if h : i = Fin.last N then jStar else σ (i.castPred h)
  have hπc : ∀ i : Fin N, π i.castSucc = σ i := by
    intro i
    simp [π, Fin.castSucc_ne_last]
  have hπl : π (Fin.last N) = jStar := by simp [π]
  have hcnt : ∀ j, (Finset.univ.filter (fun i : Fin (N + 1) => π i = j)).card =
      (Finset.univ.filter (fun i : Fin N => σ i = j)).card + (if jStar = j then 1 else 0) := by
    intro j
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [hπc, hπl]
  refine ⟨π, hπl, ?_, ?_, ?_⟩
  · intro i
    rw [hπc]; exact hσE i
  · rw [hcnt, hload_star]; simp
  · intro j hj
    rw [hcnt, if_neg (Ne.symm hj)]
    have h1 := hload_ge j
    have h2 := hload_le j
    have h3 : cap j = ⌈a j⌉₊ := by simp [cap, hj]
    have h4 := Nat.ceil_le_floor_add_one (a j)
    omega
