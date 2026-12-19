-- Prove2me | solution 1 for DynamicPFClustering.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:34:26.326431+00:00
-- url     : https://prove2.me/submissions/a417dda2-39c7-4c0b-888a-8f070c2a711e

import Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement

set_option autoImplicit false

open Classical


-- ===== Solutions/R/QGC.lean =====



namespace DynamicPFClustering

namespace RP

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

theorem rb_mono (P : Problem Agent X) {S T : Group Agent} (hST : S ⊆ T) (hS : S.Nonempty) :
    P.ballRadius S ≤ P.ballRadius T :=
  P.ball_minimal S (P.ballCenter T) (P.ballRadius T) hS (P.ballCenter_feasible T)
    (fun i hi => P.ball_contains T i (hST hi))

theorem dist_le_two_rb (P : Problem Agent X) {S : Group Agent} {i j : Agent} (hi : i ∈ S)
    (hj : j ∈ S) : dist (P.location i) (P.location j) ≤ 2 * P.ballRadius S := by
  have h1 := P.ball_contains S i hi
  have h2 := P.ball_contains S j hj
  have := dist_triangle_right (P.location i) (P.location j) (P.ballCenter S)
  linarith

theorem localRadius_le (P : Problem Agent X) {N S : Population Agent} {h : ℕ} {i : Agent}
    (hSN : S ⊆ N) (hi : i ∈ S) (hS : h ≤ S.card) :
    P.localRadius N h i ≤ P.ballRadius S :=
  P.localBall_minimal N h i S (hSN hi) (hS.trans (Finset.card_le_card hSN)) hSN hi hS

theorem localRadius_anti (P : Problem Agent X) {N N' : Population Agent} {h : ℕ} {i : Agent}
    (hNN : N ⊆ N') (hi : i ∈ N) (hN : h ≤ N.card) :
    P.localRadius N' h i ≤ P.localRadius N h i :=
  localRadius_le P ((P.localBall_subset N h i).trans hNN) (P.localBall_mem N h i hi hN)
    (P.localBall_card N h i hi hN)

theorem localRadius_nonneg (P : Problem Agent X) (N : Population Agent) (h : ℕ) (i : Agent) :
    0 ≤ P.localRadius N h i := P.ballRadius_nonneg _

theorem mem_covered {groups : GroupFamily Agent} {i : Agent} :
    i ∈ covered groups ↔ ∃ G ∈ groups, i ∈ G := by
  simp [covered]

theorem subset_covered {groups : GroupFamily Agent} {G : Group Agent} (hG : G ∈ groups) :
    G ⊆ covered groups := fun i hi => mem_covered.2 ⟨G, hG, hi⟩

theorem covered_union (A B : GroupFamily Agent) :
    covered (A ∪ B) = covered A ∪ covered B := by
  ext i; simp [mem_covered, or_and_right, exists_or]

/-- Invariant of QualifiedGroupCapture states. -/
structure QInv (P : Problem Agent X) (N input : Population Agent) (h : ℕ)
    (s : QualifiedCaptureState Agent) : Prop where
  working_sub : s.working ⊆ input
  group_sub : ∀ G ∈ s.groups, G ⊆ input
  group_card : ∀ G ∈ s.groups, G.card = h
  group_qual : ∀ G ∈ s.groups, IsQualified P N h G
  disj_working : ∀ G ∈ s.groups, Disjoint G s.working
  pairwise : PairwiseDisjoint s.groups
  trapped : ∀ S : Group Agent, S ⊆ input \ covered s.groups → IsQualified P N h S →
    S ⊆ s.working

theorem QInv.init (P : Problem Agent X) (N input : Population Agent) (h : ℕ) :
    QInv P N input h { working := input, groups := ∅ } where
  working_sub := subset_rfl
  group_sub := by simp
  group_card := by simp
  group_qual := by simp
  disj_working := by simp
  pairwise := by simp [PairwiseDisjoint]
  trapped := fun S hS _ => hS.trans Finset.sdiff_subset

theorem QInv.step {P : Problem Agent X} {N input : Population Agent} {h : ℕ}
    (hsub : input ⊆ N) (hh : 1 ≤ h) {s s' : QualifiedCaptureState Agent}
    (hI : QInv P N input h s) (hstep : QualifiedCaptureStep P N h s s') :
    QInv P N input h s' := by
  obtain ⟨B, ⟨hBw, hBc, hBmin⟩, hcase⟩ := hstep
  dsimp only at hcase
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, hBc]; omega
  rcases hcase with ⟨_, hw, hg⟩ | ⟨hbad, hw, hg⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hw]; exact Finset.sdiff_subset.trans hI.working_sub
    · rw [hg]; exact hI.group_sub
    · rw [hg]; exact hI.group_card
    · rw [hg]; exact hI.group_qual
    · rw [hg, hw]; intro G hG
      exact (hI.disj_working G hG).mono_right Finset.sdiff_subset
    · rw [hg]; exact hI.pairwise
    · intro S hS hq
      rw [hg] at hS
      have hSw := hI.trapped S hS hq
      rw [hw]
      intro i hi
      refine Finset.mem_sdiff.2 ⟨hSw hi, ?_⟩
      intro hib
      rw [Finset.mem_filter] at hib
      obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hq.2.1
      have hTne : T.Nonempty := by rw [← Finset.card_pos, hTc]; omega
      have h1 := hBmin T (hTS.trans hSw) hTc
      have h2 := rb_mono P hTS hTne
      have h3 := hq.2.2 i hi
      have h4 := hib.2
      linarith
  · have hBsub : B ⊆ input := hBw.trans hI.working_sub
    have hBq : IsQualified P N h B := by
      refine ⟨hBsub.trans hsub, hBc.ge, ?_⟩
      intro i hi
      by_contra hc
      push Not at hc
      have : i ∈ B.filter fun i => 2 * P.localRadius N h i < P.ballRadius B :=
        Finset.mem_filter.2 ⟨hi, hc⟩
      rw [hbad] at this
      simp at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hw]; exact Finset.sdiff_subset.trans hI.working_sub
    · rw [hg]; intro G hG
      rcases Finset.mem_insert.1 hG with rfl | hG
      · exact hBsub
      · exact hI.group_sub G hG
    · rw [hg]; intro G hG
      rcases Finset.mem_insert.1 hG with rfl | hG
      · exact hBc
      · exact hI.group_card G hG
    · rw [hg]; intro G hG
      rcases Finset.mem_insert.1 hG with rfl | hG
      · exact hBq
      · exact hI.group_qual G hG
    · rw [hg, hw]; intro G hG
      rcases Finset.mem_insert.1 hG with rfl | hG
      · exact Finset.disjoint_sdiff
      · exact (hI.disj_working G hG).mono_right Finset.sdiff_subset
    · rw [hg]; intro G hG H hH hGH
      rcases Finset.mem_insert.1 hG with hG1 | hG1 <;>
        rcases Finset.mem_insert.1 hH with hH1 | hH1
      · exact absurd (hG1.trans hH1.symm) hGH
      · subst hG1; exact ((hI.disj_working H hH1).mono_right hBw).symm
      · subst hH1; exact (hI.disj_working G hG1).mono_right hBw
      · exact hI.pairwise G hG1 H hH1 hGH
    · intro S hS hq
      rw [hg] at hS
      have hS' : S ⊆ input \ covered s.groups := by
        intro i hi
        have := hS hi
        rw [Finset.mem_sdiff, mem_covered] at this ⊢
        refine ⟨this.1, fun ⟨G, hG, hiG⟩ => this.2 ⟨G, Finset.mem_insert_of_mem hG, hiG⟩⟩
      have hSw := hI.trapped S hS' hq
      rw [hw]
      intro i hi
      refine Finset.mem_sdiff.2 ⟨hSw hi, fun hiB => ?_⟩
      have := hS hi
      rw [Finset.mem_sdiff, mem_covered] at this
      exact this.2 ⟨B, Finset.mem_insert_self _ _, hiB⟩

/-- Full specification of QualifiedGroupCapture (contains Lemma 4.2). -/
theorem qgc_spec {P : Problem Agent X} {N input : Population Agent} {h : ℕ}
    {groups : GroupFamily Agent} (hsub : input ⊆ N)
    (hq : QualifiedGroupCapture P N input h groups) :
    1 ≤ h ∧ PairwiseDisjoint groups ∧
      (∀ G ∈ groups, G ⊆ input ∧ G.card = h ∧ IsQualified P N h G) ∧
      ¬ ∃ S : Group Agent, S ⊆ input \ covered groups ∧ IsQualified P N h S := by
  obtain ⟨final, hrt, hcard, rfl⟩ := hq
  have hh : 1 ≤ h := by omega
  have hI : QInv P N input h final := by
    clear hcard
    induction hrt with
    | refl => exact QInv.init P N input h
    | tail _ hst ih => exact ih.step hsub hh hst
  refine ⟨hh, hI.pairwise, fun G hG => ⟨hI.group_sub G hG, hI.group_card G hG,
    hI.group_qual G hG⟩, ?_⟩
  rintro ⟨S, hS, hq⟩
  have := Finset.card_le_card (hI.trapped S hS hq)
  have := hq.2.1
  omega

/-- QualifiedGroupCapture always terminates when `1 ≤ h`. -/
theorem qgc_exists (P : Problem Agent X) (N input : Population Agent) (h : ℕ) (hh : 1 ≤ h) :
    ∃ groups, QualifiedGroupCapture P N input h groups := by
  suffices H : ∀ n, ∀ s : QualifiedCaptureState Agent, s.working.card = n →
      ∃ final, Relation.ReflTransGen (QualifiedCaptureStep P N h) s final ∧
        final.working.card < h by
    obtain ⟨final, h1, h2⟩ := H _ { working := input, groups := ∅ } rfl
    exact ⟨final.groups, final, h1, h2, rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs
  by_cases hlt : s.working.card < h
  · exact ⟨s, Relation.ReflTransGen.refl, hlt⟩
  push Not at hlt
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image (s.working.powersetCard h)
    P.ballRadius (Finset.powersetCard_nonempty.2 hlt)
  rw [Finset.mem_powersetCard] at hBmem
  have hBmin' : IsMinimumHGroup P s.working h B := by
    refine ⟨hBmem.1, hBmem.2, fun S hS hSc => hBmin S ?_⟩
    rw [Finset.mem_powersetCard]; exact ⟨hS, hSc⟩
  have hBne : B.Nonempty := by rw [← Finset.card_pos, hBmem.2]; omega
  set bad := B.filter fun i => 2 * P.localRadius N h i < P.ballRadius B with hbad_def
  by_cases hb : bad.Nonempty
  · let s' : QualifiedCaptureState Agent := { working := s.working \ bad, groups := s.groups }
    have hlt' : s'.working.card < n := by
      rw [← hs]
      apply Finset.card_lt_card
      refine Finset.sdiff_ssubset ((Finset.filter_subset _ _).trans hBmem.1) hb
    obtain ⟨final, h1, h2⟩ := ih _ hlt' s' rfl
    refine ⟨final, Relation.ReflTransGen.head ?_ h1, h2⟩
    exact ⟨B, hBmin', Or.inl ⟨hb, rfl, rfl⟩⟩
  · have hb' : bad = ∅ := Finset.not_nonempty_iff_eq_empty.1 hb
    let s' : QualifiedCaptureState Agent :=
      { working := s.working \ B, groups := insert B s.groups }
    have hlt' : s'.working.card < n := by
      rw [← hs]
      apply Finset.card_lt_card
      exact Finset.sdiff_ssubset hBmem.1 hBne
    obtain ⟨final, h1, h2⟩ := ih _ hlt' s' rfl
    refine ⟨final, Relation.ReflTransGen.head ?_ h1, h2⟩
    exact ⟨B, hBmin', Or.inr ⟨hb', rfl, rfl⟩⟩

end RP

end DynamicPFClustering


-- ===== Solutions/R/PF.lean =====



namespace DynamicPFClustering

namespace RP

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- The chain argument of Lemma 4.9, Case 3: from any agent, a chain of local balls with
halving radii reaches an assigned agent. -/
theorem chain (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (groups : GroupFamily Agent) (hN : h ≤ N.card)
    (hmax : ¬ ∃ S : Group Agent, S ⊆ N \ covered groups ∧ IsQualified P N h S) :
    ∀ j ∈ N, ∃ G ∈ groups, ∃ i ∈ G,
      dist (P.location j) (P.location i) ≤ 4 * P.localRadius N h j ∧
      P.localRadius N h i ≤ P.localRadius N h j := by
  suffices H : ∀ m, ∀ j ∈ N,
      (N.filter fun j' => P.localRadius N h j' < P.localRadius N h j).card = m →
      ∃ G ∈ groups, ∃ i ∈ G,
        dist (P.location j) (P.location i) ≤ 4 * P.localRadius N h j ∧
        P.localRadius N h i ≤ P.localRadius N h j from
    fun j hj => H _ j hj rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j hj hm
  set B := P.localBall N h j with hB
  have hBN : B ⊆ N := P.localBall_subset N h j
  have hjB : j ∈ B := P.localBall_mem N h j hj hN
  have hBc : h ≤ B.card := P.localBall_card N h j hj hN
  have hRj : P.localRadius N h j = P.ballRadius B := rfl
  have hR0 := localRadius_nonneg P N h j
  by_cases hcov : ∃ i ∈ B, i ∈ covered groups
  · obtain ⟨i, hiB, hic⟩ := hcov
    obtain ⟨G, hG, hiG⟩ := mem_covered.1 hic
    refine ⟨G, hG, i, hiG, ?_, ?_⟩
    · have := dist_le_two_rb P hjB hiB
      rw [hRj]; rw [hRj] at hR0; linarith
    · rw [hRj]; exact localRadius_le P hBN hiB hBc
  · push Not at hcov
    have hBU : B ⊆ N \ covered groups := fun i hi => Finset.mem_sdiff.2 ⟨hBN hi, hcov i hi⟩
    have hnq : ¬ IsQualified P N h B := fun hq => hmax ⟨B, hBU, hq⟩
    simp only [IsQualified, not_and, not_forall, not_le] at hnq
    obtain ⟨j1, hj1B, hj1⟩ := hnq hBN hBc
    have hj1N : j1 ∈ N := hBN hj1B
    have hlt : P.localRadius N h j1 < P.localRadius N h j := by
      have := localRadius_nonneg P N h j1
      rw [hRj]; linarith
    have hm' : (N.filter fun j' => P.localRadius N h j' < P.localRadius N h j1).card < m := by
      rw [← hm]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j1, Finset.mem_filter.2 ⟨hj1N, hlt⟩, fun h' => ?_⟩
        exact lt_irrefl _ (Finset.mem_filter.1 h').2
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hlt⟩
    obtain ⟨G, hG, i, hiG, hd, hR⟩ := ih _ hm' j1 hj1N rfl
    refine ⟨G, hG, i, hiG, ?_, hR.trans hlt.le⟩
    have h1 := dist_le_two_rb P hjB hj1B
    have h2 := dist_triangle (P.location j) (P.location j1) (P.location i)
    rw [hRj] at hlt ⊢
    linarith

/-- Lemma 4.9 (general form). -/
theorem pf_of_maximal (P : Problem Agent X) (N : Population Agent) (C : CenterSet X) (h : ℕ)
    (groups : GroupFamily Agent) (alpha : ℝ) (halpha : 1 ≤ alpha)
    (hmax : IsMaximalQualifiedFamily P N h groups)
    (hserve : ∀ G ∈ groups, ∃ c ∈ C, dist (P.ballCenter G) c ≤ alpha * P.ballRadius G) :
    P.SatisfiesPF N C 1 (2 * alpha + 4) h := by
  obtain ⟨_, hqual, hno⟩ := hmax
  refine ⟨le_rfl, by linarith, ?_⟩
  intro S hSN hSc y hy
  have hSc' : h ≤ S.card := by exact_mod_cast (by simpa using hSc : (h : ℝ) ≤ S.card)
  have hh : 1 ≤ h := by
    by_contra h0
    have h0 : h = 0 := by omega
    apply hno
    refine ⟨∅, Finset.empty_subset _, Finset.empty_subset _, by simp [h0], by simp⟩
  have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
  have hNc : h ≤ N.card := hSc'.trans (Finset.card_le_card hSN)
  obtain ⟨i', hi'S, hi'max⟩ := Finset.exists_max_image S (fun i => dist (P.location i) y) hSne
  set r := dist (P.location i') y with hr
  have hrbS : P.ballRadius S ≤ r := P.ball_minimal S y r hSne hy hi'max
  have hr0 : 0 ≤ r := dist_nonneg
  suffices hc : ∃ c ∈ C, dist y c ≤ (2 * alpha + 3) * r by
    obtain ⟨c, hc, hd⟩ := hc
    refine ⟨i', hi'S, c, hc, ?_⟩
    have := dist_triangle (P.location i') y c
    rw [← hr] at this ⊢
    linarith
  by_cases hcov : ∃ i ∈ S, i ∈ covered groups
  · obtain ⟨i, hiS, hic⟩ := hcov
    obtain ⟨G, hG, hiG⟩ := mem_covered.1 hic
    obtain ⟨c, hcC, hcd⟩ := hserve G hG
    refine ⟨c, hcC, ?_⟩
    have hq := (hqual G hG).2.2 i hiG
    have hR := localRadius_le P hSN hiS hSc'
    have hrbG : P.ballRadius G ≤ 2 * r := by linarith
    have hrbG0 := P.ballRadius_nonneg G
    have h1 := dist_triangle4 y (P.location i) (P.ballCenter G) c
    have h2 : dist y (P.location i) ≤ r := by rw [dist_comm]; exact hi'max i hiS
    have h3 := P.ball_contains G i hiG
    have h4 : alpha * P.ballRadius G ≤ alpha * (2 * r) :=
      mul_le_mul_of_nonneg_left hrbG (by linarith)
    nlinarith
  · push Not at hcov
    have hSU : S ⊆ N \ covered groups := fun i hi => Finset.mem_sdiff.2 ⟨hSN hi, hcov i hi⟩
    have hnq : ¬ IsQualified P N h S := fun hq => hno ⟨S, hSU, hq⟩
    simp only [IsQualified, not_and, not_forall, not_le] at hnq
    obtain ⟨i0, hi0S, hi0⟩ := hnq hSN hSc'
    obtain ⟨G, hG, i, hiG, hd, hR⟩ := chain P N h groups hNc hno i0 (hSN hi0S)
    obtain ⟨c, hcC, hcd⟩ := hserve G hG
    refine ⟨c, hcC, ?_⟩
    have hq := (hqual G hG).2.2 i hiG
    have hrbG : P.ballRadius G ≤ r := by linarith
    have hrbG0 := P.ballRadius_nonneg G
    have h1 := dist_triangle4 y (P.location i0) (P.location i) (P.ballCenter G)
    have h1' := dist_triangle y (P.ballCenter G) c
    have h2 : dist y (P.location i0) ≤ r := by rw [dist_comm]; exact hi'max i0 hi0S
    have h3 := P.ball_contains G i hiG
    have h4 : alpha * P.ballRadius G ≤ alpha * r :=
      mul_le_mul_of_nonneg_left hrbG (by linarith)
    have h5 : 0 ≤ (alpha - 1) * r := mul_nonneg (by linarith) hr0
    linarith

end RP

end DynamicPFClustering


open DynamicPFClustering in
theorem solution {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (N : Population Agent) (C : CenterSet X) (k h : ℕ)
    (groups : GroupFamily Agent) (alpha : ℝ)
    (halpha : 1 ≤ alpha)
    (hC : ∀ c ∈ C, c ∈ P.feasible) (hcard : C.card ≤ k)
    (hmax : IsMaximalQualifiedFamily P N h groups)
    (hserve : ∀ G ∈ groups, ∃ c ∈ C,
      dist (P.ballCenter G) c ≤ alpha * P.ballRadius G) :
    P.SatisfiesPF N C 1 (2 * alpha + 4) h := 
  DynamicPFClustering.RP.pf_of_maximal P N C h groups alpha halpha hmax hserve
