-- Prove2me | solution 1 for AxiomaticProportionality.proposition_17_npr_witness
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:54:01.555671+00:00
-- url     : https://prove2.me/submissions/7d1e4137-ec25-4194-9676-8ef563fc63b5

import Mathlib
import Definitions.hex_d3.hex_a5.Def_AxiomaticProportionality_VariantNotions

open AxiomaticProportionality

theorem P4AP17_nonempty (I : Instance) (ℓ : ℕ) (h1 : 1 ≤ ℓ) (N' : Finset (Fin I.n))
    (hL : I.IsLarge ℓ N') : N'.Nonempty := by
  rcases N'.eq_empty_or_nonempty with h | h
  · subst h
    unfold Instance.IsLarge at hL
    rw [Finset.card_empty, mul_zero] at hL
    have := Nat.mul_le_mul h1 I.n_pos
    omega
  · exact h

theorem P4AP17_cardle (I : Instance) (N' : Finset (Fin I.n)) : N'.card ≤ I.n := by
  calc N'.card ≤ (Finset.univ : Finset (Fin I.n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = I.n := by simp

/-- sufficient condition for NPR: every ℓ-large group inside a support has all members at
least ℓ-satisfied. -/
theorem P4AP17_npr_of (I : Instance) (W : Finset ℕ) (hW : I.IsCommittee W)
    (h : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k → ∀ c ∈ I.C \ W, ∀ N' ⊆ I.supporters c,
      I.IsLarge ℓ N' → ∀ i ∈ N', ℓ ≤ (I.A i ∩ W).card) : W ∈ NPR I := by
  refine ⟨hW, 1, one_pos, ?_⟩
  intro ℓ h1 h2 c hc N' hN hL
  have hne := P4AP17_nonempty I ℓ h1 N' hL
  have hpos : (0 : ℝ) < N'.card := by exact_mod_cast hne.card_pos
  rw [le_div_iff₀ hpos]
  have : ∑ i ∈ N', (ℓ : ℝ) ≤ ∑ i ∈ N', ((I.A i ∩ W).card : ℝ) :=
    Finset.sum_le_sum fun i hi => by exact_mod_cast h ℓ h1 h2 c hc N' hN hL i hi
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  linarith

theorem P4AP17_npr_wp (I : Instance) (A' : Fin I.n → Finset ℕ) (hA' : ∀ i, A' i ⊆ I.C)
    (W : Finset ℕ) (hW : I.IsCommittee W)
    (h : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ I.k → ∀ c ∈ I.C \ W, ∀ N' : Finset (Fin I.n),
      (∀ i ∈ N', c ∈ A' i) → ℓ * I.n ≤ I.k * N'.card → ∀ i ∈ N', ℓ ≤ (A' i ∩ W).card) :
    W ∈ NPR (I.withProfile A' hA') := by
  apply P4AP17_npr_of (I.withProfile A' hA') W hW
  intro ℓ h1 h2 c hc N' hN hL i hi
  refine h ℓ h1 h2 c hc N' (fun j hj => ?_) hL i hi
  have h' := hN hj
  exact (Finset.mem_filter.1 h').2

theorem P4AP17_wf : IsWitnessFunction NPR wNPR := by
  refine ⟨?_, ?_, ?_⟩
  · intro I W _ h
    obtain ⟨ℓ, h1, -, c, -, -, hL, -⟩ := h
    have := P4AP17_nonempty I ℓ h1 ∅ hL
    simp at this
  · intro I W hW
    constructor
    · intro hW'
      obtain ⟨-, ε, hε, hcond⟩ := hW'
      ext N'
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨ℓ, h1, h2, c, hc, hN, hL, hsum⟩
      have hne := P4AP17_nonempty I ℓ h1 N' hL
      have hpos : (0 : ℝ) < N'.card := by exact_mod_cast hne.card_pos
      have := hcond ℓ h1 h2 c hc N' hN hL
      rw [le_div_iff₀ hpos] at this
      have hs : ((∑ i ∈ N', (I.A i ∩ W).card : ℕ) : ℝ) + N'.card ≤ ℓ * N'.card := by
        exact_mod_cast hsum
      push_cast at hs
      nlinarith
    · intro he
      refine ⟨hW, 1 / I.n, by have := I.n_pos; positivity, ?_⟩
      intro ℓ h1 h2 c hc N' hN hL
      have hnot : N' ∉ wNPR I W := by rw [he]; exact id
      have hsum : ℓ * N'.card < (∑ i ∈ N', (I.A i ∩ W).card) + N'.card := by
        by_contra hcon
        push Not at hcon
        exact hnot ⟨ℓ, h1, h2, c, hc, hN, hL, hcon⟩
      have hne := P4AP17_nonempty I ℓ h1 N' hL
      have hm : 1 ≤ N'.card := hne.card_pos
      have hmn := P4AP17_cardle I N'
      have hpos : (0 : ℝ) < N'.card := by exact_mod_cast hne.card_pos
      have hnpos : (0 : ℝ) < I.n := by exact_mod_cast I.n_pos
      rw [le_div_iff₀ hpos]
      have hs : (ℓ : ℝ) * N'.card + 1 ≤ ((∑ i ∈ N', (I.A i ∩ W).card : ℕ) : ℝ) + N'.card := by
        exact_mod_cast hsum
      push_cast at hs
      have hmn' : (N'.card : ℝ) ≤ I.n := by exact_mod_cast hmn
      have : (1 / (I.n : ℝ)) * N'.card ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one hnpos]; exact hmn'
      nlinarith
  · intro I I₂ W W₂ N' N₂ hn hN' hemb
    obtain ⟨ℓ, h1, h2, c, hc, hNc, hL, hlt⟩ := hN'
    obtain ⟨hk, hW, hW₂, φN, φC, hbij, hinj, hmaps, himg, hiff⟩ := hemb
    obtain ⟨j0, hj0⟩ := P4AP17_nonempty I ℓ h1 N' hL
    have hcA : ∀ j ∈ N', c ∈ I.A j := by
      intro j hj
      exact (Finset.mem_filter.1 (hNc hj)).2
    have hcrel : c ∈ I.relevant W N' := by
      unfold Instance.relevant
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j0, hj0, hcA j0 hj0⟩)
    have hWrel : ∀ w ∈ W, w ∈ I.relevant W N' := fun w hw => Finset.mem_union_left _ hw
    have hc2 : ∀ j ∈ N', φC c ∈ I₂.A (φN j) := fun j hj => (hiff j hj c hcrel).1 (hcA j hj)
    have hcard : N'.card = N₂.card :=
      Finset.card_nbij φN (fun a ha => hbij.mapsTo ha) hbij.injOn hbij.surjOn
    have hle : ∀ j ∈ N', (I₂.A (φN j) ∩ W₂).card ≤ (I.A j ∩ W).card := by
      intro j hj
      have hsub : I₂.A (φN j) ∩ W₂ ⊆ (I.A j ∩ W).image φC := by
        intro x hx
        rw [Finset.mem_inter] at hx
        rw [← himg] at hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx.2
        exact Finset.mem_image.2 ⟨w, Finset.mem_inter.2 ⟨(hiff j hj w (hWrel w hw)).2 hx.1, hw⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hsumeq : ∑ j ∈ N', (I₂.A (φN j) ∩ W₂).card = ∑ j₂ ∈ N₂, (I₂.A j₂ ∩ W₂).card :=
      Finset.sum_nbij φN (fun a ha => hbij.mapsTo ha) hbij.injOn hbij.surjOn (fun _ _ => rfl)
    refine ⟨ℓ, h1, hk ▸ h2, φC c, ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_sdiff]
      refine ⟨I₂.A_subset _ (hc2 j0 hj0), ?_⟩
      rw [← himg]
      intro hm
      obtain ⟨w, hw, hwc⟩ := Finset.mem_image.1 hm
      have := hinj (hWrel w hw) hcrel hwc
      subst this
      exact (Finset.mem_sdiff.1 hc).2 hw
    · intro j₂ hj₂
      obtain ⟨j, hj, rfl⟩ := hbij.surjOn hj₂
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc2 j hj⟩
    · unfold Instance.IsLarge at hL ⊢
      have e : ℓ * I₂.n = ℓ * I.n := congrArg (ℓ * ·) hn
      rw [e, hk, ← hcard]
      exact hL
    · rw [← hsumeq, ← hcard]
      exact le_trans (by have := Finset.sum_le_sum hle; omega) hlt

/-! The counterexample instance: voters 0, 1; candidates 0..4; W = {1,2,3,4}; k = 4. -/

abbrev P4AP17_I : Instance where
  n := 2
  n_pos := by norm_num
  C := {0, 1, 2, 3, 4}
  A := fun i => if i = 0 then {0, 1, 2} else {0, 1, 2, 3, 4}
  A_subset := fun i => by split <;> decide
  k := 4
  k_pos := by norm_num
  k_le_card := by decide

def P4AP17_W : Finset ℕ := {1, 2, 3, 4}

theorem P4AP17_com : P4AP17_I.IsCommittee P4AP17_W := ⟨by decide, by decide⟩

theorem P4AP17_notNPR : P4AP17_W ∉ NPR P4AP17_I := by
  rintro ⟨-, ε, hε, h⟩
  have := h 4 (by norm_num) (by decide) 0 (by decide) Finset.univ (by decide)
    (by unfold Instance.IsLarge; decide)
  have hs : (∑ i : Fin P4AP17_I.n, ((P4AP17_I.A i ∩ P4AP17_W).card : ℝ)) = 6 := by
    have : (∑ i : Fin P4AP17_I.n, (P4AP17_I.A i ∩ P4AP17_W).card) = 6 := by decide
    exact_mod_cast this
  rw [hs] at this
  have hc : ((Finset.univ : Finset (Fin P4AP17_I.n)).card : ℝ) = 2 := by
    show ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2
    simp
  rw [hc] at this
  norm_num at this
  linarith

/-- embedding a witness into a profile that keeps the ballots of its members -/
theorem P4AP17_emb (w : WitnessFn) (hw : IsWitnessFunction NPR w) (I : Instance) (W : Finset ℕ)
    (hW : I.IsCommittee W) (N' : Finset (Fin I.n)) (hN : N' ∈ w I W)
    (A' : Fin I.n → Finset ℕ) (hA' : ∀ i, A' i ⊆ I.C) (hagree : ∀ i ∈ N', A' i = I.A i) :
    N' ∈ w (I.withProfile A' hA') W := by
  have hrel : (I.withProfile A' hA').relevant W N' = I.relevant W N' := by
    show W ∪ N'.biUnion A' = W ∪ N'.biUnion I.A
    rw [Finset.biUnion_congr rfl hagree]
  refine hw.2.2 I (I.withProfile A' hA') W W N' N' rfl hN ⟨rfl, hW, hW, id, id, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.bijOn_id _
  · exact Set.injOn_id _
  · intro x hx; rw [hrel]; exact hx
  · simp
  · intro j hj c _
    show c ∈ I.A j ↔ c ∈ A' j
    rw [hagree j hj]

def P4AP17_A0 : Fin P4AP17_I.n → Finset ℕ := fun i => if i = 0 then {0, 1, 2} else {1, 2, 3, 4}
def P4AP17_A1 : Fin P4AP17_I.n → Finset ℕ := fun _ => {0, 1, 2, 3, 4}
theorem P4AP17_hA0 : ∀ i, P4AP17_A0 i ⊆ P4AP17_I.C := by decide
theorem P4AP17_hA1 : ∀ i, P4AP17_A1 i ⊆ P4AP17_I.C := by decide

theorem P4AP17_npr0 : P4AP17_W ∈ NPR (P4AP17_I.withProfile P4AP17_A0 P4AP17_hA0) := by
  apply P4AP17_npr_wp P4AP17_I P4AP17_A0 P4AP17_hA0 P4AP17_W P4AP17_com
  intro ℓ _ h2 c hc N'' hN'' hL i hi
  have hc0 : c = 0 := by
    have hc' : c ∈ ({0, 1, 2, 3, 4} : Finset ℕ) \ {1, 2, 3, 4} := hc
    have : ({0, 1, 2, 3, 4} : Finset ℕ) \ {1, 2, 3, 4} = {0} := by decide
    rw [this] at hc'
    simpa using hc'
  subst hc0
  have hsup : ∀ j ∈ N'', j = (0 : Fin 2) := by
    have key : ∀ j : Fin 2, 0 ∈ P4AP17_A0 j → j = 0 := by decide
    intro j hj
    exact key j (hN'' j hj)
  have hcard : N''.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hsup a ha, hsup b hb]
  have hL' : ℓ * 2 ≤ 4 * N''.card := hL
  rw [hsup i hi]
  have : (P4AP17_A0 0 ∩ P4AP17_W).card = 2 := by decide
  omega

theorem P4AP17_npr1 : P4AP17_W ∈ NPR (P4AP17_I.withProfile P4AP17_A1 P4AP17_hA1) := by
  apply P4AP17_npr_wp P4AP17_I P4AP17_A1 P4AP17_hA1 P4AP17_W P4AP17_com
  intro ℓ _ h2 c _ N'' _ _ i _
  have : ∀ i, (P4AP17_A1 i ∩ P4AP17_W).card = 4 := by decide
  rw [this]
  exact h2

theorem P4AP17_noID : ¬∃ w : WitnessFn, IndividualDiscontentment NPR w := by
  rintro ⟨w, hw, hID⟩
  have hne : w P4AP17_I P4AP17_W ≠ ∅ := by
    intro h
    exact P4AP17_notNPR ((hw.2.1 _ _ P4AP17_com).2 h)
  obtain ⟨N', hN'⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hNe : N' ≠ ∅ := fun h => hw.1 _ _ P4AP17_com (h ▸ hN')
  have key : ∀ (J : Instance) (hJ : J.n = 2), (∀ N'' : Finset (Fin J.n), N'' ∈ w J P4AP17_W →
      J.IsCommittee P4AP17_W → P4AP17_W ∉ NPR J) := by
    intro J _ N'' hmem hcom hnpr
    have := (hw.2.1 J P4AP17_W hcom).1 hnpr
    rw [this] at hmem
    exact hmem
  by_cases h0 : (0 : Fin 2) ∈ N' <;> by_cases h1 : (1 : Fin 2) ∈ N'
  · have hmem := hID P4AP17_I P4AP17_W P4AP17_com N' hN' 1 h1
    have hall : ∀ j : Fin 2, j ∈ N' := by intro j; fin_cases j <;> assumption
    have hnpr : P4AP17_W ∈ NPR (P4AP17_I.copyBallot N' 1) := by
      apply P4AP17_npr_wp P4AP17_I _ _ P4AP17_W P4AP17_com
      intro ℓ _ h2 c _ N'' _ _ i _
      rw [if_pos (hall i)]
      exact le_trans h2 (by decide)
    exact key (P4AP17_I.copyBallot N' 1) rfl N' hmem P4AP17_com hnpr
  · have hmem := P4AP17_emb w hw P4AP17_I P4AP17_W P4AP17_com N' hN' P4AP17_A0 P4AP17_hA0
      (by
        intro i hi
        have : i = 0 := by
          fin_cases i
          · rfl
          · exact absurd hi h1
        subst this
        decide)
    exact key (P4AP17_I.withProfile P4AP17_A0 P4AP17_hA0) rfl N' hmem P4AP17_com P4AP17_npr0
  · have hmem := P4AP17_emb w hw P4AP17_I P4AP17_W P4AP17_com N' hN' P4AP17_A1 P4AP17_hA1
      (by
        intro i hi
        have : i = 1 := by
          fin_cases i
          · exact absurd hi h0
          · rfl
        subst this
        decide)
    exact key (P4AP17_I.withProfile P4AP17_A1 P4AP17_hA1) rfl N' hmem P4AP17_com P4AP17_npr1
  · apply hNe
    ext j
    fin_cases j <;> simp_all

theorem solution :
    CohesivenessBased NPR wNPR ∧ ¬∃ w : WitnessFn, IndividualDiscontentment NPR w := by
  refine ⟨⟨P4AP17_wf, ?_⟩, P4AP17_noID⟩
  intro I W _ _ N' hN'
  obtain ⟨ℓ, h1, h2, c, hc, hNc, hL, hlt⟩ := hN'
  refine ⟨c, fun i hi => ?_⟩
  have := (Finset.mem_filter.1 (hNc hi)).2
  exact Finset.mem_sdiff.2 ⟨this, (Finset.mem_sdiff.1 hc).2⟩
