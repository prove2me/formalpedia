-- Prove2me | solution 1 for DynamicPFClustering.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:15:21.791486+00:00
-- url     : https://prove2.me/submissions/4b318512-cde7-43da-9efc-757bd0f9f67f

import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

open Classical


-- ===== Solutions/DPF/Greedy.lean =====



noncomputable section
namespace DynamicPFClustering

namespace GC

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- Invariant of reachable GreedyCapture states. -/
structure Inv (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (s : GreedyCaptureState Agent X) : Prop where
  working_sub : s.working ⊆ N
  group_sub : ∀ G ∈ s.groups, G ⊆ N
  group_disj_working : ∀ G ∈ s.groups, Disjoint G s.working
  group_card : ∀ G ∈ s.groups, h ≤ G.card
  pairwise : ∀ G ∈ s.groups, ∀ H ∈ s.groups, G ≠ H → Disjoint G H
  serve_feasible : ∀ G ∈ s.groups, s.serve G ∈ P.feasible
  serve_close : ∀ G ∈ s.groups, ∀ g ∈ G, dist (P.location g) (s.serve G) ≤ s.delta
  serve_tight : ∀ G ∈ s.groups, ∀ g ∈ G, dist (P.location g) (s.serve G) ≤ P.ballRadius G
  delta_nonneg : 0 ≤ s.delta
  no_early : ∀ r, r < s.delta → ∀ y ∈ P.feasible,
    (s.working.filter fun i => dist (P.location i) y ≤ r).card < h
  hits_far : ∀ H ∈ s.groups, ∀ i ∈ s.working, s.delta ≤ dist (P.location i) (s.serve H)

theorem filter_card_mono (W W' : Finset Agent) (hW : W' ⊆ W) (p : Agent → Prop) :
    (W'.filter p).card ≤ (W.filter p).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ hW)

theorem inv_init (P : Problem Agent X) (N : Population Agent) (h : ℕ) (hh : 1 ≤ h) :
    Inv P N h { delta := 0, working := N, groups := ∅, serve := fun G => P.ballCenter G } where
  working_sub := le_rfl
  group_sub := by simp
  group_disj_working := by simp
  group_card := by simp
  pairwise := by simp
  serve_feasible := by simp
  serve_close := by simp
  serve_tight := by simp
  delta_nonneg := le_rfl
  no_early := by
    intro r hr y _
    have : (N.filter fun i => dist (P.location i) y ≤ r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact absurd (lt_of_le_of_lt dist_nonneg (lt_of_le_of_lt hi hr)) (lt_irrefl _)
    rw [this]; simp only [Finset.card_empty]; omega
  hits_far := by simp

/-- The no-event condition implies the counting bound for all radii below the next event. -/
theorem no_early_step (P : Problem Agent X) (h : ℕ) (s : GreedyCaptureState Agent X)
    (nd : ℝ) (W' : Finset Agent) (hW : W' ⊆ s.working)
    (hold : ∀ r, r < s.delta → ∀ y ∈ P.feasible,
      (s.working.filter fun i => dist (P.location i) y ≤ r).card < h)
    (hne : NoGreedyEventBefore P h s nd) :
    ∀ r, r < nd → ∀ y ∈ P.feasible, (W'.filter fun i => dist (P.location i) y ≤ r).card < h := by
  intro r hr y hy
  refine lt_of_le_of_lt (filter_card_mono _ _ hW _) ?_
  by_cases hrd : r < s.delta
  · exact hold r hrd y hy
  · exact (hne r (not_lt.1 hrd) hr).2 y hy

/-- Groups captured at an open event are enclosed by the capturing center within their minimum
enclosing radius. -/
theorem open_tight (P : Problem Agent X) (h : ℕ) (hh : 1 ≤ h) (s : GreedyCaptureState Agent X)
    (nd : ℝ) (c : X)
    (hold : ∀ r, r < s.delta → ∀ y ∈ P.feasible,
      (s.working.filter fun i => dist (P.location i) y ≤ r).card < h)
    (hne : NoGreedyEventBefore P h s nd)
    (hB : h ≤ (s.working.filter fun i => dist (P.location i) c ≤ nd).card) :
    ∀ g ∈ (s.working.filter fun i => dist (P.location i) c ≤ nd),
      dist (P.location g) c ≤ P.ballRadius (s.working.filter fun i => dist (P.location i) c ≤ nd) := by
  set B := s.working.filter fun i => dist (P.location i) c ≤ nd with hBdef
  intro g hg
  by_contra hlt
  push_neg at hlt
  have hgB : dist (P.location g) c ≤ nd := (Finset.mem_filter.1 hg).2
  have hρ : P.ballRadius B < nd := lt_of_lt_of_le hlt hgB
  have hcnt := no_early_step P h s nd s.working le_rfl hold hne (P.ballRadius B) hρ
    (P.ballCenter B) (P.ballCenter_feasible B)
  have hsub : B ⊆ s.working.filter fun i => dist (P.location i) (P.ballCenter B) ≤ P.ballRadius B := by
    intro i hi
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, P.ball_contains B i hi⟩
  have := Finset.card_le_card hsub
  omega

theorem inv_step (P : Problem Agent X) (N : Population Agent) (h : ℕ) (hh : 1 ≤ h)
    (s s' : GreedyCaptureState Agent X) (hI : Inv P N h s) (hst : GreedyCaptureStep P h s s') :
    Inv P N h s' := by
  obtain ⟨hd, hd0, hcase⟩ := hst
  rcases hcase with ⟨G, hG, hne, hhit, hw, hg, hs⟩ | ⟨c, hc, hB, hne, hw, hg, hsB, hsH⟩
  · -- hit event
    have hWsub : s'.working ⊆ s.working := by rw [hw]; exact Finset.sdiff_subset
    exact {
      working_sub := hWsub.trans hI.working_sub
      group_sub := by rw [hg]; exact hI.group_sub
      group_disj_working := by
        rw [hg]; intro H hH; exact (hI.group_disj_working H hH).mono_right hWsub
      group_card := by rw [hg]; exact hI.group_card
      pairwise := by rw [hg]; exact hI.pairwise
      serve_feasible := by rw [hg, hs]; exact hI.serve_feasible
      serve_close := by
        rw [hg, hs]; intro H hH g hgH; exact (hI.serve_close H hH g hgH).trans hd
      serve_tight := by rw [hg, hs]; exact hI.serve_tight
      delta_nonneg := hd0
      no_early := no_early_step P h s s'.delta s'.working hWsub hI.no_early hne
      hits_far := by
        rw [hg, hs]
        intro H hH i hi
        rw [hw] at hi
        obtain ⟨hiw, hinot⟩ := Finset.mem_sdiff.1 hi
        by_contra hlt
        push_neg at hlt
        by_cases hrd : dist (P.location i) (s.serve H) < s.delta
        · exact absurd (hI.hits_far H hH i hiw) (not_le.2 hrd)
        · have := (hne _ (not_lt.1 hrd) hlt).1 H hH
          rw [Finset.filter_eq_empty_iff] at this
          exact this hiw le_rfl }
  · -- open event
    set B := s.working.filter fun i => dist (P.location i) c ≤ s'.delta with hBdef
    have hWsub : s'.working ⊆ s.working := by rw [hw]; exact Finset.sdiff_subset
    have hBsub : B ⊆ s.working := Finset.filter_subset _ _
    have hBne : B.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hh hB)
    have hBnot : B ∉ s.groups := by
      intro hBg
      obtain ⟨x, hx⟩ := hBne
      exact Finset.disjoint_left.1 (hI.group_disj_working B hBg) hx (hBsub hx)
    have htight := open_tight P h hh s s'.delta c hI.no_early hne hB
    exact {
      working_sub := hWsub.trans hI.working_sub
      group_sub := by
        rw [hg]; intro H hH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · exact hBsub.trans hI.working_sub
        · exact hI.group_sub H hH
      group_disj_working := by
        rw [hg, hw]; intro H hH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · exact Finset.disjoint_sdiff
        · exact (hI.group_disj_working H hH).mono_right Finset.sdiff_subset
      group_card := by
        rw [hg]; intro H hH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · exact hB
        · exact hI.group_card H hH
      pairwise := by
        rw [hg]; intro G1 hG1 G2 hG2 hne12
        rcases Finset.mem_insert.1 hG1 with rfl | hG1 <;>
          rcases Finset.mem_insert.1 hG2 with rfl | hG2
        · exact absurd rfl hne12
        · exact ((hI.group_disj_working G2 hG2).mono_right hBsub).symm
        · exact (hI.group_disj_working G1 hG1).mono_right hBsub
        · exact hI.pairwise G1 hG1 G2 hG2 hne12
      serve_feasible := by
        rw [hg]; intro H hH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · rw [hsB]; exact hc
        · rw [hsH H hH]; exact hI.serve_feasible H hH
      serve_close := by
        rw [hg]; intro H hH g hgH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · rw [hsB]; exact (Finset.mem_filter.1 hgH).2
        · rw [hsH H hH]; exact (hI.serve_close H hH g hgH).trans hd
      serve_tight := by
        rw [hg]; intro H hH g hgH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · rw [hsB]; exact htight g hgH
        · rw [hsH H hH]; exact hI.serve_tight H hH g hgH
      delta_nonneg := hd0
      no_early := no_early_step P h s s'.delta s'.working hWsub hI.no_early hne
      hits_far := by
        rw [hg]
        intro H hH i hi
        rw [hw] at hi
        obtain ⟨hiw, hinot⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 hH with rfl | hH
        · rw [hsB]
          by_contra hlt; push_neg at hlt
          exact hinot (Finset.mem_filter.2 ⟨hiw, hlt.le⟩)
        · rw [hsH H hH]
          by_contra hlt
          push_neg at hlt
          by_cases hrd : dist (P.location i) (s.serve H) < s.delta
          · exact absurd (hI.hits_far H hH i hiw) (not_le.2 hrd)
          · have := (hne _ (not_lt.1 hrd) hlt).1 H hH
            rw [Finset.filter_eq_empty_iff] at this
            exact this hiw le_rfl }

theorem inv_reach (P : Problem Agent X) (N : Population Agent) (h : ℕ) (hh : 1 ≤ h)
    (s : GreedyCaptureState Agent X)
    (hr : Relation.ReflTransGen (GreedyCaptureStep P h)
      { delta := 0, working := N, groups := ∅, serve := fun G => P.ballCenter G } s) :
    Inv P N h s := by
  induction hr with
  | refl => exact inv_init P N h hh
  | tail _ hst ih => exact inv_step P N h hh _ _ ih hst

theorem h_pos_of_gc {P : Problem Agent X} {N : Population Agent} {h : ℕ}
    {groups : GroupFamily Agent} {serve : Group Agent → X}
    (H : GreedyCapture P N h groups serve) : 1 ≤ h := by
  obtain ⟨f, _, hc, _⟩ := H
  omega

/-- Output properties of GreedyCapture. -/
theorem output_props {P : Problem Agent X} {N : Population Agent} {h : ℕ}
    {groups : GroupFamily Agent} {serve : Group Agent → X}
    (H : GreedyCapture P N h groups serve) :
    (∀ G ∈ groups, G ⊆ N) ∧ (∀ G ∈ groups, h ≤ G.card) ∧
    (∀ G ∈ groups, ∀ H ∈ groups, G ≠ H → Disjoint G H) ∧
    (∀ G ∈ groups, serve G ∈ P.feasible) ∧
    (∀ G ∈ groups, ∀ g ∈ G, dist (P.location g) (serve G) ≤ P.ballRadius G) := by
  have hh := h_pos_of_gc H
  obtain ⟨f, hr, _, rfl, rfl⟩ := H
  have I := inv_reach P N h hh f hr
  exact ⟨I.group_sub, I.group_card, I.pairwise, I.serve_feasible, I.serve_tight⟩

/-- Coverage (the corrected Lemma 5.3, in the form used downstream). -/
theorem cover {P : Problem Agent X} {N : Population Agent} {h : ℕ}
    {groups : GroupFamily Agent} {serve : Group Agent → X}
    (H : GreedyCapture P N h groups serve)
    (S : Group Agent) (y : X) (r : ℝ) (hS : S ⊆ N) (hcard : h ≤ S.card) (hy : y ∈ P.feasible)
    (hr : ∀ i ∈ S, dist (P.location i) y ≤ r) :
    ∃ G ∈ groups, ∃ p ∈ S, (∀ g ∈ G, dist (P.location g) (serve G) ≤ r) ∧
      dist (P.location p) (serve G) ≤ r := by
  have hh := h_pos_of_gc H
  obtain ⟨f, hreach, hfc, rfl, rfl⟩ := H
  let Good : GreedyCaptureState Agent X → Agent → Prop := fun s p =>
    ∃ G ∈ s.groups, (∀ g ∈ G, dist (P.location g) (s.serve G) ≤ r) ∧
      dist (P.location p) (s.serve G) ≤ r
  have hSne : S.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hh hcard)
  have hr0 : 0 ≤ r := by
    obtain ⟨i, hi⟩ := hSne; exact le_trans dist_nonneg (hr i hi)
  -- Good persists along steps
  have good_step : ∀ s s' p, GreedyCaptureStep P h s s' → Good s p → Good s' p := by
    intro s s' p hst ⟨G, hG, hGr, hp⟩
    obtain ⟨_, _, hcase⟩ := hst
    rcases hcase with ⟨_, _, _, _, _, hg, hs⟩ | ⟨c, _, _, _, _, hg, _, hsH⟩
    · exact ⟨G, by rw [hg]; exact hG, by rw [hs]; exact hGr, by rw [hs]; exact hp⟩
    · exact ⟨G, by rw [hg]; exact Finset.mem_insert_of_mem hG, by rw [hsH G hG]; exact hGr,
        by rw [hsH G hG]; exact hp⟩
  let Q : GreedyCaptureState Agent X → Prop := fun s =>
    (s.delta ≤ r ∧ ∀ p ∈ S, p ∉ s.working → Good s p) ∨ ∃ p ∈ S, p ∉ s.working ∧ Good s p
  have hQ : ∀ s, Relation.ReflTransGen (GreedyCaptureStep P h)
      { delta := 0, working := N, groups := ∅, serve := fun G => P.ballCenter G } s → Q s := by
    intro s hs
    induction hs with
    | refl =>
      left
      refine ⟨hr0, fun p hp hpn => absurd (hS hp) hpn⟩
    | tail hreach' hst ih =>
      rename_i b c
      have I := inv_reach P N h hh b hreach'
      have hstep := hst
      obtain ⟨hd, hd0, hcase⟩ := hst
      rcases ih with ⟨hbr, hgood⟩ | ⟨p, hpS, hpw, hpg⟩
      · by_cases hcr : c.delta ≤ r
        · left
          refine ⟨hcr, fun p hpS hpn => ?_⟩
          by_cases hpb : p ∈ b.working
          · -- p removed at this step
            rcases hcase with ⟨G, hG, _, _, hw, hg, hs⟩ | ⟨c0, _, _, _, hw, hg, hsB, _⟩
            · rw [hw] at hpn
              have hph : dist (P.location p) (b.serve G) ≤ c.delta := by
                by_contra hlt
                exact hpn (Finset.mem_sdiff.2 ⟨hpb, fun hm => hlt (Finset.mem_filter.1 hm).2⟩)
              refine ⟨G, by rw [hg]; exact hG, ?_, by rw [hs]; exact hph.trans hcr⟩
              rw [hs]; intro g hgG
              exact ((I.serve_close G hG g hgG).trans hd).trans hcr
            · rw [hw] at hpn
              have hph : dist (P.location p) c0 ≤ c.delta := by
                by_contra hlt
                exact hpn (Finset.mem_sdiff.2 ⟨hpb, fun hm => hlt (Finset.mem_filter.1 hm).2⟩)
              refine ⟨b.working.filter fun i => dist (P.location i) c0 ≤ c.delta,
                by rw [hg]; exact Finset.mem_insert_self _ _, ?_, by rw [hsB]; exact hph.trans hcr⟩
              rw [hsB]; intro g hgG
              exact (Finset.mem_filter.1 hgG).2.trans hcr
          · exact good_step b c p hstep (hgood p hpS hpb)
        · push_neg at hcr
          by_cases hall : S ⊆ b.working
          · exfalso
            have hne : NoGreedyEventBefore P h b c.delta := by
              rcases hcase with ⟨_, _, hne, _⟩ | ⟨_, _, _, hne, _⟩ <;> exact hne
            have hcnt := (hne r hbr hcr).2 y hy
            have hsub : S ⊆ b.working.filter fun i => dist (P.location i) y ≤ r :=
              fun i hi => Finset.mem_filter.2 ⟨hall hi, hr i hi⟩
            have := Finset.card_le_card hsub
            omega
          · obtain ⟨p, hpS, hpb⟩ := Finset.not_subset.1 hall
            right
            have hWsub : c.working ⊆ b.working := by
              rcases hcase with ⟨_, _, _, _, hw, _⟩ | ⟨_, _, _, _, hw, _⟩ <;>
                rw [hw] <;> exact Finset.sdiff_subset
            exact ⟨p, hpS, fun hm => hpb (hWsub hm), good_step b c p hstep (hgood p hpS hpb)⟩
      · right
        have hWsub : c.working ⊆ b.working := by
          rcases hcase with ⟨_, _, _, _, hw, _⟩ | ⟨_, _, _, _, hw, _⟩ <;>
            rw [hw] <;> exact Finset.sdiff_subset
        exact ⟨p, hpS, fun hm => hpw (hWsub hm), good_step b c p hstep hpg⟩
  have hS' : ¬ S ⊆ f.working := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨p, hpS, hpf⟩ := Finset.not_subset.1 hS'
  rcases hQ f hreach with ⟨_, hgood⟩ | ⟨q, hqS, _, hqg⟩
  · obtain ⟨G, hG, hGr, hp⟩ := hgood p hpS hpf
    exact ⟨G, hG, p, hpS, hGr, hp⟩
  · obtain ⟨G, hG, hGr, hq⟩ := hqg
    exact ⟨G, hG, q, hqS, hGr, hq⟩

end GC

end DynamicPFClustering


-- ===== Solutions/DPF/GreedyExists.lean =====



noncomputable section
namespace DynamicPFClustering

namespace GC

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- Invariant used to build a terminating run. -/
structure EInv (P : Problem Agent X) (h : ℕ) (s : GreedyCaptureState Agent X) : Prop where
  delta_nonneg : 0 ≤ s.delta
  no_early : ∀ r, r < s.delta → ∀ y ∈ P.feasible,
    (s.working.filter fun i => dist (P.location i) y ≤ r).card < h
  hits_far : ∀ H ∈ s.groups, ∀ i ∈ s.working, s.delta ≤ dist (P.location i) (s.serve H)
  disj : ∀ G ∈ s.groups, Disjoint G s.working

theorem exists_final (P : Problem Agent X) (h : ℕ) (hh : 1 ≤ h) :
    ∀ n, ∀ s : GreedyCaptureState Agent X, s.working.card = n → EInv P h s →
      ∃ f, Relation.ReflTransGen (GreedyCaptureStep P h) s f ∧ f.working.card < h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn hE
  by_cases hsmall : s.working.card < h
  · exact ⟨s, Relation.ReflTransGen.refl, hsmall⟩
  push_neg at hsmall
  have hopen_ne : (s.working.powersetCard h).Nonempty := Finset.powersetCard_nonempty.2 hsmall
  set radii := (s.working.powersetCard h).image fun S => P.ballRadius S with hradii
  have hrad_ne : radii.Nonempty := hopen_ne.image _
  set δb := radii.min' hrad_ne with hδb
  obtain ⟨S0, hS0, hS0r⟩ := Finset.mem_image.1 (Finset.min'_mem radii hrad_ne)
  rw [← hδb] at hS0r
  have hS0sub : S0 ⊆ s.working := (Finset.mem_powersetCard.1 hS0).1
  have hS0card : S0.card = h := (Finset.mem_powersetCard.1 hS0).2
  have hS0ne : S0.Nonempty := Finset.card_pos.1 (by omega)
  -- counts below δb
  have below : ∀ r, r < δb → ∀ y ∈ P.feasible,
      (s.working.filter fun i => dist (P.location i) y ≤ r).card < h := by
    intro r hr y hy
    by_contra hge
    push_neg at hge
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hge
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    have hTr : P.ballRadius T ≤ r := P.ball_minimal T y r hTne hy
      (fun i hi => (Finset.mem_filter.1 (hT hi)).2)
    have hTm : T ∈ s.working.powersetCard h :=
      Finset.mem_powersetCard.2 ⟨hT.trans (Finset.filter_subset _ _), hTc⟩
    have : δb ≤ P.ballRadius T := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hTm)
    linarith
  have hdb : s.delta ≤ δb := by
    by_contra hlt
    push_neg at hlt
    have := hE.no_early δb hlt (P.ballCenter S0) (P.ballCenter_feasible S0)
    have hsub : S0 ⊆ s.working.filter fun i => dist (P.location i) (P.ballCenter S0) ≤ δb :=
      fun i hi => Finset.mem_filter.2 ⟨hS0sub hi, hS0r ▸ P.ball_contains S0 i hi⟩
    have := Finset.card_le_card hsub
    omega
  set hits := (s.groups ×ˢ s.working).image fun x => dist (P.location x.2) (s.serve x.1)
    with hhits
  have mem_hits : ∀ H ∈ s.groups, ∀ i ∈ s.working, dist (P.location i) (s.serve H) ∈ hits :=
    fun H hH i hi => Finset.mem_image.2 ⟨(H, i), Finset.mem_product.2 ⟨hH, hi⟩, rfl⟩
  by_cases hcase : ∃ hne : hits.Nonempty, hits.min' hne < δb
  · -- hit event
    obtain ⟨hne, hlt⟩ := hcase
    set δa := hits.min' hne with hδa
    obtain ⟨⟨H0, i0⟩, hx0, hx0r⟩ := Finset.mem_image.1 (Finset.min'_mem hits hne)
    rw [← hδa] at hx0r
    obtain ⟨hH0, hi0⟩ := Finset.mem_product.1 hx0
    simp only at hH0 hi0 hx0r
    have hmin : ∀ H ∈ s.groups, ∀ i ∈ s.working, δa ≤ dist (P.location i) (s.serve H) := by
      intro H hH i hi
      exact Finset.min'_le _ _ (mem_hits H hH i hi)
    set hit := s.working.filter fun i => dist (P.location i) (s.serve H0) ≤ δa with hhit
    have hi0hit : i0 ∈ hit := Finset.mem_filter.2 ⟨hi0, hx0r.le⟩
    let s' : GreedyCaptureState Agent X :=
      { delta := δa, working := s.working \ hit, groups := s.groups, serve := s.serve }
    have hda : s.delta ≤ δa := hE.hits_far H0 hH0 i0 hi0 |>.trans hx0r.le
    have hne' : NoGreedyEventBefore P h s δa := by
      intro r hr1 hr2
      refine ⟨fun H hH => ?_, fun y hy => below r (hr2.trans hlt) y hy⟩
      rw [Finset.filter_eq_empty_iff]
      intro i hi hle
      linarith [hmin H hH i hi]
    have hstep : GreedyCaptureStep P h s s' :=
      ⟨hda, le_trans hE.delta_nonneg hda, Or.inl ⟨H0, hH0, hne', ⟨i0, hi0hit⟩, rfl, rfl, rfl⟩⟩
    have hcard : s'.working.card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) ⟨i0, hi0hit⟩)
    have hE' : EInv P h s' := {
      delta_nonneg := le_trans hE.delta_nonneg hda
      no_early := no_early_step P h s δa s'.working Finset.sdiff_subset hE.no_early hne'
      hits_far := fun H hH i hi => hmin H hH i (Finset.mem_sdiff.1 hi).1
      disj := fun G hG => (hE.disj G hG).mono_right Finset.sdiff_subset }
    obtain ⟨f, hf, hfc⟩ := ih _ hcard s' rfl hE'
    exact ⟨f, Relation.ReflTransGen.head hstep hf, hfc⟩
  · -- open event
    push_neg at hcase
    set c := P.ballCenter S0 with hc
    set B := s.working.filter fun i => dist (P.location i) c ≤ δb with hB
    have hS0B : S0 ⊆ B :=
      fun i hi => Finset.mem_filter.2 ⟨hS0sub hi, hS0r ▸ P.ball_contains S0 i hi⟩
    have hBcard : h ≤ B.card := hS0card ▸ Finset.card_le_card hS0B
    have hBne : B.Nonempty := hS0ne.mono hS0B
    have hmin : ∀ H ∈ s.groups, ∀ i ∈ s.working, δb ≤ dist (P.location i) (s.serve H) := by
      intro H hH i hi
      have hmem : dist (P.location i) (s.serve H) ∈ hits := mem_hits H hH i hi
      exact (hcase ⟨_, hmem⟩).trans (Finset.min'_le _ _ hmem)
    have hBnot : B ∉ s.groups := by
      intro hBg
      obtain ⟨x, hx⟩ := hBne
      exact Finset.disjoint_left.1 (hE.disj B hBg) hx (Finset.mem_filter.1 hx).1
    let s' : GreedyCaptureState Agent X :=
      { delta := δb, working := s.working \ B, groups := insert B s.groups,
        serve := Function.update s.serve B c }
    have hne' : NoGreedyEventBefore P h s δb := by
      intro r hr1 hr2
      refine ⟨fun H hH => ?_, fun y hy => below r hr2 y hy⟩
      rw [Finset.filter_eq_empty_iff]
      intro i hi hle
      linarith [hmin H hH i hi]
    have hserveH : ∀ H ∈ s.groups, s'.serve H = s.serve H := by
      intro H hH
      have : H ≠ B := fun e => hBnot (e ▸ hH)
      simp [s', Function.update_of_ne this]
    have hstep : GreedyCaptureStep P h s s' :=
      ⟨hdb, le_trans hE.delta_nonneg hdb, Or.inr ⟨c, P.ballCenter_feasible S0, hBcard, hne',
        rfl, rfl, Function.update_self _ _ _, hserveH⟩⟩
    have hcard : s'.working.card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) hBne)
    have hE' : EInv P h s' := {
      delta_nonneg := le_trans hE.delta_nonneg hdb
      no_early := no_early_step P h s δb s'.working Finset.sdiff_subset hE.no_early hne'
      hits_far := by
        intro H hH i hi
        obtain ⟨hiw, hiB⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 hH with hHB | hH
        · have : s'.serve H = c := by rw [hHB]; exact Function.update_self _ _ _
          rw [this]
          by_contra hlt; push_neg at hlt
          exact hiB (Finset.mem_filter.2 ⟨hiw, hlt.le⟩)
        · rw [hserveH H hH]; exact hmin H hH i hiw
      disj := by
        intro G hG
        rcases Finset.mem_insert.1 hG with hGB | hG
        · rw [hGB]; exact Finset.disjoint_sdiff
        · exact (hE.disj G hG).mono_right Finset.sdiff_subset }
    obtain ⟨f, hf, hfc⟩ := ih _ hcard s' rfl hE'
    exact ⟨f, Relation.ReflTransGen.head hstep hf, hfc⟩

/-- GreedyCapture always has an output for a positive threshold. -/
theorem exists_gc (P : Problem Agent X) (N : Population Agent) (h : ℕ) (hh : 1 ≤ h) :
    ∃ groups serve, GreedyCapture P N h groups serve := by
  have hE : EInv P h { delta := 0, working := N, groups := ∅, serve := fun G => P.ballCenter G } :=
    { delta_nonneg := le_rfl
      no_early := (inv_init P N h hh).no_early
      hits_far := by simp
      disj := by simp }
  obtain ⟨f, hf, hfc⟩ := exists_final P h hh _ _ rfl hE
  exact ⟨f.groups, f.serve, f, hf, hfc, rfl, rfl⟩

end GC

end DynamicPFClustering


-- ===== Solutions/DPF/Steps.lean =====



noncomputable section
namespace DynamicPFClustering

namespace Dyn

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-! ### OpenAndDrop -/

theorem oad_card {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) : out.card = old.card := by
  rcases H with ⟨_, rfl⟩ | ⟨ho, d, hd, _, rfl⟩
  · rfl
  · rw [Finset.card_erase_of_mem hd, Finset.card_insert_of_notMem ho]; simp

theorem oad_mem {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) (c : X) (hc : c ∈ req) (hc' : c ∈ insert o old) :
    c ∈ out := by
  rcases H with ⟨ho, rfl⟩ | ⟨_, d, _, hdr, rfl⟩
  · rcases Finset.mem_insert.1 hc' with rfl | h
    · exact ho
    · exact h
  · exact Finset.mem_erase.2 ⟨fun e => hdr (e ▸ hc), hc'⟩

theorem oad_sub {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) : out ⊆ insert o old := by
  rcases H with ⟨_, rfl⟩ | ⟨_, d, _, _, rfl⟩
  · exact Finset.subset_insert _ _
  · exact Finset.erase_subset _ _

theorem oad_recourse {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) : (old \ out).card ≤ 1 ∧ (out \ old).card ≤ 1 := by
  rcases H with ⟨_, rfl⟩ | ⟨ho, d, hd, _, rfl⟩
  · simp
  · constructor
    · apply Finset.card_le_one.2
      intro a ha b hb
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_and, not_or] at ha hb
      have h1 : a = d := by by_contra hne; exact (ha.2 hne).2 ha.1
      have h2 : b = d := by by_contra hne; exact (hb.2 hne).2 hb.1
      rw [h1, h2]
    · apply Finset.card_le_one.2
      intro a ha b hb
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at ha hb
      have h1 : a = o := by rcases ha.1.2 with h | h; exact h; exact absurd h ha.2
      have h2 : b = o := by rcases hb.1.2 with h | h; exact h; exact absurd h hb.2
      rw [h1, h2]

theorem oad_feasible (P : Problem Agent X) {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) (hold : ∀ c ∈ old, c ∈ P.feasible) (ho : o ∈ P.feasible) :
    ∀ c ∈ out, c ∈ P.feasible := by
  intro c hc
  rcases Finset.mem_insert.1 (oad_sub H hc) with rfl | h
  · exact ho
  · exact hold c h

theorem oad_exists (old : CenterSet X) (o : X) (req : CenterSet X) (k : ℕ)
    (hold : old.card = k) (hreq : req.card ≤ k) : ∃ out, OpenAndDrop old o req out := by
  by_cases ho : o ∈ old
  · exact ⟨old, Or.inl ⟨ho, rfl⟩⟩
  · have hc : req.card < (insert o old).card := by
      rw [Finset.card_insert_of_notMem ho]; omega
    obtain ⟨d, hd, hdr⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨_, Or.inr ⟨ho, d, hd, hdr, rfl⟩⟩

theorem recourse_two {C0 C1 C2 : CenterSet X}
    (h1 : (C0 \ C1).card ≤ 1 ∧ (C1 \ C0).card ≤ 1)
    (h2 : (C1 \ C2).card ≤ 1 ∧ (C2 \ C1).card ≤ 1) : RecourseAtMost 2 C0 C2 := by
  constructor
  · calc (C0 \ C2).card ≤ ((C0 \ C1) ∪ (C1 \ C2)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hx1 : x ∈ C1
          · exact Or.inr ⟨hx1, hx.2⟩
          · exact Or.inl ⟨hx.1, hx1⟩
      _ ≤ (C0 \ C1).card + (C1 \ C2).card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  · calc (C2 \ C0).card ≤ ((C2 \ C1) ∪ (C1 \ C0)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hx1 : x ∈ C1
          · exact Or.inr ⟨hx1, hx.2⟩
          · exact Or.inl ⟨hx.1, hx1⟩
      _ ≤ (C2 \ C1).card + (C1 \ C0).card := Finset.card_union_le _ _
      _ ≤ 2 := by omega

theorem recourse_zero_one {C : CenterSet X} : (C \ C).card ≤ 1 ∧ (C \ C).card ≤ 1 := by simp

/-! ### Metric facts -/

theorem centers_close_of_not_disjoint (P : Problem Agent X) {G B : Group Agent}
    (h : ¬ Disjoint G B) :
    dist (P.ballCenter G) (P.ballCenter B) ≤ P.ballRadius G + P.ballRadius B := by
  obtain ⟨j, hjG, hjB⟩ := Finset.not_disjoint_iff.1 h
  calc dist (P.ballCenter G) (P.ballCenter B)
      ≤ dist (P.ballCenter G) (P.location j) + dist (P.location j) (P.ballCenter B) :=
        dist_triangle _ _ _
    _ ≤ P.ballRadius G + P.ballRadius B := by
        rw [dist_comm]; exact add_le_add (P.ball_contains G j hjG) (P.ball_contains B j hjB)

theorem localRadius_le (P : Problem Agent X) (W S : Population Agent) (h : ℕ) (a : Agent)
    (hS : S ⊆ W) (ha : a ∈ S) (hh : h ≤ S.card) :
    P.localRadius W h a ≤ P.ballRadius S :=
  P.localBall_minimal W h a S (hS ha) (hh.trans (Finset.card_le_card hS)) hS ha hh

theorem rb_le (P : Problem Agent X) (S : Group Agent) (y : X) (r : ℝ) (hS : S.Nonempty)
    (hy : y ∈ P.feasible) (hr : ∀ i ∈ S, dist (P.location i) y ≤ r) : P.ballRadius S ≤ r :=
  P.ball_minimal S y r hS hy hr

/-! ### Coverage -/

/-- `x` is covered at level `ρ` by a maintained group served at its true center. -/
def Cov (P : Problem Agent X) (K : ℝ) (s : DynamicState Agent X) (x : X) (ρ : ℝ) : Prop :=
  ∃ G ∈ s.groups, s.serve G = P.ballCenter G ∧
    dist x (P.ballCenter G) + K * P.ballRadius G ≤ ρ

/-- Serving centers are selected. -/
def SIC (s : DynamicState Agent X) : Prop := ∀ G ∈ s.groups, s.serve G ∈ s.centers

theorem Cov.center {P : Problem Agent X} {K : ℝ} {s : DynamicState Agent X} {x : X} {ρ : ℝ}
    (hK : 0 ≤ K) (hs : SIC s) (H : Cov P K s x ρ) : ∃ c ∈ s.centers, dist x c ≤ ρ := by
  obtain ⟨G, hG, hsv, hd⟩ := H
  refine ⟨P.ballCenter G, hsv ▸ hs G hG, ?_⟩
  have := mul_nonneg hK (P.ballRadius_nonneg G)
  linarith

theorem Cov.mono_rho {P : Problem Agent X} {K : ℝ} {s : DynamicState Agent X} {x : X}
    {ρ ρ' : ℝ} (H : Cov P K s x ρ) (hρ : ρ ≤ ρ') : Cov P K s x ρ' := by
  obtain ⟨G, hG, hsv, hd⟩ := H
  exact ⟨G, hG, hsv, hd.trans hρ⟩

/-- Monotonicity of a within-cycle transition. -/
structure Mono (P : Problem Agent X) (β : ℝ) (s s' : DynamicState Agent X) : Prop where
  keep : ∀ G ∈ s.groups, G ∈ s'.groups →
    s'.serve G = s.serve G ∨ s'.serve G = P.ballCenter G
  replace : ∀ G ∈ s.groups, G ∉ s'.groups → ∃ B ∈ s'.groups,
    s'.serve B = P.ballCenter B ∧ ¬ Disjoint G B ∧ β * P.ballRadius B < P.ballRadius G
  fresh : ∀ G ∈ s'.groups, G ∉ s.groups → s'.serve G = P.ballCenter G

/-- The chain constant `(β+1)/(β-1) = 1 + 2/(β-1)`. -/
def Kc (β : ℝ) : ℝ := (β + 1) / (β - 1)

theorem Kc_pos {β : ℝ} (hβ : 1 < β) : 0 < Kc β := by
  unfold Kc; apply div_pos <;> linarith

theorem Kc_one_lt {β : ℝ} (hβ : 1 < β) : 1 < Kc β := by
  unfold Kc; rw [lt_div_iff₀ (by linarith)]; linarith

theorem Kc_rel {β : ℝ} (hβ : 1 < β) : 1 + Kc β = β * (Kc β - 1) := by
  unfold Kc
  have : β - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Replacing a group by a much smaller intersecting group keeps coverage. -/
theorem cov_replace (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {G B : Group Agent}
    (hdis : ¬ Disjoint G B) (hr : β * P.ballRadius B < P.ballRadius G) (x : X) :
    dist x (P.ballCenter B) + Kc β * P.ballRadius B ≤
      dist x (P.ballCenter G) + Kc β * P.ballRadius G := by
  have h1 := centers_close_of_not_disjoint P hdis
  have h2 : dist x (P.ballCenter B) ≤ dist x (P.ballCenter G) +
      dist (P.ballCenter G) (P.ballCenter B) := dist_triangle _ _ _
  have hK := Kc_rel hβ
  have hK1 : 0 < Kc β - 1 := by linarith [Kc_one_lt hβ]
  have h3 : (1 + Kc β) * P.ballRadius B ≤ (Kc β - 1) * P.ballRadius G := by
    rw [hK]
    calc β * (Kc β - 1) * P.ballRadius B = (Kc β - 1) * (β * P.ballRadius B) := by ring
      _ ≤ (Kc β - 1) * P.ballRadius G := mul_le_mul_of_nonneg_left hr.le hK1.le
  nlinarith

theorem cov_mono (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {s s' : DynamicState Agent X}
    (hM : Mono P β s s') {x : X} {ρ : ℝ} (H : Cov P (Kc β) s x ρ) : Cov P (Kc β) s' x ρ := by
  obtain ⟨G, hG, hsv, hd⟩ := H
  by_cases hG' : G ∈ s'.groups
  · refine ⟨G, hG', ?_, hd⟩
    rcases hM.keep G hG hG' with h | h
    · rw [h, hsv]
    · exact h
  · obtain ⟨B, hB, hsB, hdis, hr⟩ := hM.replace G hG hG'
    exact ⟨B, hB, hsB, (cov_replace P hβ hdis hr x).trans hd⟩

/-- A group that is (still) present or has been replaced along a chain is covered at its own
level `Kc β * r_ball`. -/
theorem cov_self (P : Problem Agent X) {K : ℝ} {s : DynamicState Agent X} {G : Group Agent}
    (hG : G ∈ s.groups) (hs : s.serve G = P.ballCenter G) :
    Cov P K s (P.ballCenter G) (K * P.ballRadius G) :=
  ⟨G, hG, hs, by simp⟩

/-! ### The three within-cycle transitions -/

theorem vgu_unfold {P : Problem Agent X} {β : ℝ} {k : ℕ} {a : Agent}
    {s s' : DynamicState Agent X} (hV : ValidGroupUpdate P β k a s s') :
    IsInsertion s.population s'.population a ∧ s'.working = insert a s.working ∧
    s'.deleted = s.deleted ∧ s'.h = s.h ∧ s'.hOld = s.hOld ∧
    s'.resetGroups = s.resetGroups ∧
    ((s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a)) = ∅ ∧
        s'.groups = insert (P.localBall s'.working s.h a) s.groups ∧
        s'.serve (P.localBall s'.working s.h a) = P.ballCenter (P.localBall s'.working s.h a) ∧
        (∀ G ∈ s.groups, s'.serve G = s.serve G) ∧
        OpenAndDrop s.centers (P.ballCenter (P.localBall s'.working s.h a))
          (servingCenters s'.serve s'.groups) s'.centers) ∨
     ((s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a))).Nonempty ∧
      ∃ Gstar ∈ s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a)),
        (∀ G ∈ s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a)),
          P.ballRadius Gstar ≤ P.ballRadius G) ∧
        ((β * P.localRadius s'.working s.h a < P.ballRadius Gstar ∧
            s'.groups = insert (P.localBall s'.working s.h a)
              (s.groups \ s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a))) ∧
            s'.serve (P.localBall s'.working s.h a) =
              P.ballCenter (P.localBall s'.working s.h a) ∧
            (∀ G ∈ s.groups \ s.groups.filter
                (fun G => ¬ Disjoint G (P.localBall s'.working s.h a)),
              s'.serve G = s.serve G) ∧
            OpenAndDrop s.centers (P.ballCenter (P.localBall s'.working s.h a))
              (servingCenters s'.serve s'.groups) s'.centers) ∨
         (P.ballRadius Gstar ≤ β * P.localRadius s'.working s.h a ∧
            s'.groups = s.groups ∧ s'.serve Gstar = P.ballCenter Gstar ∧
            (∀ G ∈ s.groups, G ≠ Gstar → s'.serve G = s.serve G) ∧
            OpenAndDrop s.centers (P.ballCenter Gstar)
              (servingCenters s'.serve s'.groups) s'.centers)))) := hV

/-- Facts about a within-cycle step needed by all invariants. -/
structure InStep (P : Problem Agent X) (β : ℝ) (k : ℕ) (s s' : DynamicState Agent X) : Prop where
  mono : Mono P β s s'
  h_eq : s'.h = s.h
  hOld_eq : s'.hOld = s.hOld
  work_sup : s.working ⊆ s'.working
  rg_sub : s'.resetGroups ⊆ s.resetGroups
  rg_drop : ∀ G ∈ s.resetGroups, G ∉ s'.resetGroups → G ∈ s'.groups →
    s'.serve G = P.ballCenter G
  sic : SIC s → SIC s'
  centers : P.IsCenterSolution s.centers k → P.IsCenterSolution s'.centers k
  recourse : (s.centers \ s'.centers).card ≤ 1 ∧ (s'.centers \ s.centers).card ≤ 1

theorem sic_of_oad {s s' : DynamicState Agent X} {o : X}
    (H : OpenAndDrop s.centers o (servingCenters s'.serve s'.groups) s'.centers)
    (hmem : ∀ G ∈ s'.groups, s'.serve G = o ∨ s'.serve G ∈ s.centers) : SIC s' := by
  intro G hG
  apply oad_mem H
  · exact Finset.mem_image_of_mem _ hG
  · rcases hmem G hG with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem h

theorem centers_of_oad (P : Problem Agent X) {k : ℕ} {s s' : DynamicState Agent X} {o : X}
    {req : CenterSet X} (H : OpenAndDrop s.centers o req s'.centers) (ho : o ∈ P.feasible) :
    P.IsCenterSolution s.centers k → P.IsCenterSolution s'.centers k := by
  intro hC
  exact ⟨oad_feasible P H hC.1 ho, (oad_card H).trans hC.2⟩

theorem vgu_instep (P : Problem Agent X) {β : ℝ} {k : ℕ} {a : Agent}
    {s s' : DynamicState Agent X} (hV : ValidGroupUpdate P β k a s s') : InStep P β k s s' := by
  obtain ⟨_, hw, _, hh, hho, hrg, hcase⟩ := vgu_unfold hV
  set B := P.localBall s'.working s.h a with hB
  set ov := s.groups.filter (fun G => ¬ Disjoint G B) with hov
  have hwork : s.working ⊆ s'.working := by rw [hw]; exact Finset.subset_insert _ _
  rcases hcase with ⟨hov0, hg, hsB, hsG, hoad⟩ | ⟨hovne, Gs, hGs, hmin, hc⟩
  · -- B does not overlap
    have hBnot : ∀ G ∈ s.groups, G ≠ B → True := fun _ _ _ => trivial
    refine ⟨⟨?_, ?_, ?_⟩, hh, hho, hwork, by rw [hrg], ?_, ?_, ?_, oad_recourse hoad⟩
    · intro G hG _; exact Or.inl (hsG G hG)
    · intro G hG hG'; rw [hg] at hG'; exact absurd (Finset.mem_insert_of_mem hG) hG'
    · intro G hG hG'
      rw [hg] at hG
      rcases Finset.mem_insert.1 hG with rfl | h
      · exact hsB
      · exact absurd h hG'
    · intro G _ hG'; rw [hrg] at hG'; exact absurd ‹G ∈ s.resetGroups› hG'
    · intro hS
      apply sic_of_oad hoad
      intro G hG
      rw [hg] at hG
      rcases Finset.mem_insert.1 hG with rfl | h
      · exact Or.inl hsB
      · exact Or.inr (hsG G h ▸ hS G h)
    · exact centers_of_oad P hoad (P.ballCenter_feasible _)
  · obtain ⟨hGs_mem, hGs_dis⟩ := Finset.mem_filter.1 hGs
    rcases hc with ⟨hlt, hg, hsB, hsG, hoad⟩ | ⟨hle, hg, hsGs, hsG, hoad⟩
    · -- replace overlapping groups by B
      refine ⟨⟨?_, ?_, ?_⟩, hh, hho, hwork, by rw [hrg], ?_, ?_, ?_, oad_recourse hoad⟩
      · intro G hG hG'
        rw [hg] at hG'
        rcases Finset.mem_insert.1 hG' with rfl | h
        · exact Or.inr hsB
        · exact Or.inl (hsG G h)
      · intro G hG hG'
        have hGov : G ∈ ov := by
          by_contra hn
          exact hG' (by rw [hg]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hG, hn⟩))
        refine ⟨B, by rw [hg]; exact Finset.mem_insert_self _ _, hsB,
          (Finset.mem_filter.1 hGov).2, ?_⟩
        have := hmin G hGov
        unfold Problem.localRadius at hlt
        linarith
      · intro G hG hG'
        rw [hg] at hG
        rcases Finset.mem_insert.1 hG with rfl | h
        · exact hsB
        · exact absurd (Finset.mem_sdiff.1 h).1 hG'
      · intro G _ hG'; rw [hrg] at hG'; exact absurd ‹G ∈ s.resetGroups› hG'
      · intro hS
        apply sic_of_oad hoad
        intro G hG
        rw [hg] at hG
        rcases Finset.mem_insert.1 hG with rfl | h
        · exact Or.inl hsB
        · exact Or.inr (hsG G h ▸ hS G (Finset.mem_sdiff.1 h).1)
      · exact centers_of_oad P hoad (P.ballCenter_feasible _)
    · -- keep groups, open the true center of Gstar
      refine ⟨⟨?_, ?_, ?_⟩, hh, hho, hwork, by rw [hrg], ?_, ?_, ?_, oad_recourse hoad⟩
      · intro G hG _
        by_cases hGG : G = Gs
        · rw [hGG]; exact Or.inr hsGs
        · exact Or.inl (hsG G hG hGG)
      · intro G hG hG'; rw [hg] at hG'; exact absurd hG hG'
      · intro G hG hG'; rw [hg] at hG; exact absurd hG hG'
      · intro G _ hG'; rw [hrg] at hG'; exact absurd ‹G ∈ s.resetGroups› hG'
      · intro hS
        apply sic_of_oad hoad
        intro G hG
        rw [hg] at hG
        by_cases hGG : G = Gs
        · rw [hGG]; exact Or.inl hsGs
        · exact Or.inr (hsG G hG hGG ▸ hS G hG)
      · exact centers_of_oad P hoad (P.ballCenter_feasible _)

/-- Coverage of the inserted agent right after ValidGroupUpdate (proof of Lemma 5.6). -/
theorem vgu_cov (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} {a : Agent}
    {s s' : DynamicState Agent X} (hV : ValidGroupUpdate P β k a s s')
    (hcard : s.h ≤ s'.working.card) :
    Cov P (Kc β) s' (P.location a)
      ((2 + β * (1 + Kc β)) * P.localRadius s'.working s.h a) := by
  obtain ⟨_, hw, _, _, _, _, hcase⟩ := vgu_unfold hV
  set B := P.localBall s'.working s.h a with hB
  set R := P.localRadius s'.working s.h a with hR
  have hRB : R = P.ballRadius B := rfl
  have haW : a ∈ s'.working := by rw [hw]; exact Finset.mem_insert_self _ _
  have haB : a ∈ B := P.localBall_mem _ _ _ haW hcard
  have hdaB : dist (P.location a) (P.ballCenter B) ≤ R := P.ball_contains B a haB
  have hR0 : 0 ≤ R := P.ballRadius_nonneg _
  have hK := Kc_pos hβ
  have hKB : (1 + Kc β) * R ≤ (2 + β * (1 + Kc β)) * R := by
    apply mul_le_mul_of_nonneg_right _ hR0
    nlinarith
  rcases hcase with ⟨_, hg, hsB, _, _⟩ | ⟨_, Gs, hGs, _, hc⟩
  · refine ⟨B, by rw [hg]; exact Finset.mem_insert_self _ _, hsB, ?_⟩
    rw [← hRB]; nlinarith
  · rcases hc with ⟨_, hg, hsB, _, _⟩ | ⟨hle, hg, hsGs, _, _⟩
    · refine ⟨B, by rw [hg]; exact Finset.mem_insert_self _ _, hsB, ?_⟩
      rw [← hRB]; nlinarith
    · obtain ⟨hGs_mem, hGs_dis⟩ := Finset.mem_filter.1 hGs
      refine ⟨Gs, by rw [hg]; exact hGs_mem, hsGs, ?_⟩
      obtain ⟨j, hjG, hjB⟩ := Finset.not_disjoint_iff.1 hGs_dis
      have h1 : dist (P.location a) (P.ballCenter Gs) ≤ R + R + P.ballRadius Gs := by
        calc dist (P.location a) (P.ballCenter Gs)
            ≤ dist (P.location a) (P.ballCenter B) + dist (P.ballCenter B) (P.location j) +
              dist (P.location j) (P.ballCenter Gs) := dist_triangle4 _ _ _ _
          _ ≤ R + R + P.ballRadius Gs := by
              gcongr
              · rw [dist_comm]; exact hRB ▸ P.ball_contains B j hjB
              · exact P.ball_contains Gs j hjG
      have h2 : (1 + Kc β) * P.ballRadius Gs ≤ (1 + Kc β) * (β * R) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      nlinarith

theorem bd_instep (P : Problem Agent X) {β : ℝ} {k : ℕ} {d : Agent}
    {s s' : DynamicState Agent X} (hD : BufferedDeletion d s s') : InStep P β k s s' := by
  obtain ⟨_, hw, _, hg, hrg, hc, hsv, hh, hho⟩ := hD
  refine ⟨⟨?_, ?_, ?_⟩, hh, hho, by rw [hw], by rw [hrg], ?_, ?_, ?_, ?_⟩
  · intro G _ _; exact Or.inl (by rw [hsv])
  · intro G hG hG'; rw [hg] at hG'; exact absurd hG hG'
  · intro G hG hG'; rw [hg] at hG; exact absurd hG hG'
  · intro G hG hG'; rw [hrg] at hG'; exact absurd hG hG'
  · intro hS G hG; rw [hc, hsv]; rw [hg] at hG; exact hS G hG
  · intro hC; rw [hc]; exact hC
  · rw [hc]; simp

theorem gr_instep (P : Problem Agent X) {β : ℝ} {k : ℕ}
    {s s' : DynamicState Agent X} (hG : GradualReplacement P s s') : InStep P β k s s' := by
  obtain ⟨_, _, _, hg, hh, hho, hcase⟩ := hG
  rcases hcase with ⟨_, rfl⟩ | ⟨G, hGm, hrg, hsG, hsH, hoad⟩
  · exact ⟨⟨fun _ _ _ => Or.inl rfl, fun _ hG hG' => absurd hG hG', fun _ hG hG' => absurd hG hG'⟩,
      rfl, rfl, le_rfl, le_rfl, fun _ _ h => absurd ‹_› h, id, id, by simp⟩
  · have hrgs : s'.resetGroups ⊆ s.resetGroups := by rw [hrg]; exact Finset.erase_subset _ _
    refine ⟨⟨?_, ?_, ?_⟩, hh, hho, by rw [‹s'.working = s.working›], hrgs, ?_, ?_, ?_,
      oad_recourse hoad⟩
    · intro H hH _
      by_cases hHG : H = G
      · rw [hHG]; exact Or.inr hsG
      · exact Or.inl (hsH H hH hHG)
    · intro H hH hH'; rw [hg] at hH'; exact absurd hH hH'
    · intro H hH hH'; rw [hg] at hH; exact absurd hH hH'
    · intro H _ hH' _
      rw [hrg] at hH'
      by_cases hHG : H = G
      · rw [hHG]; exact hsG
      · exact absurd (Finset.mem_erase.2 ⟨hHG, ‹H ∈ s.resetGroups›⟩) hH'
    · intro hS
      apply sic_of_oad hoad
      intro H hH
      rw [hg] at hH
      by_cases hHG : H = G
      · rw [hHG]; exact Or.inl hsG
      · exact Or.inr (hsH H hH hHG ▸ hS H hH)
    · exact centers_of_oad P hoad (P.ballCenter_feasible _)

end Dyn

end DynamicPFClustering


-- ===== Solutions/DPF/Segment.lean =====



noncomputable section
namespace DynamicPFClustering

namespace Dyn

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- Factor of Lemma 5.6: `2 + β(1+K) = 4 + 2β + 2/(β-1)`. -/
def Lp (β : ℝ) : ℝ := 2 + β * (1 + Kc β)
/-- End-of-cycle factor of Lemma 5.7 (distance form): `5 + 2β + 2/(β-1)`. -/
def Le (β : ℝ) : ℝ := 1 + Lp β
/-- Mid-cycle factor of Lemma 5.8/5.9 (distance form): `11 + 2β + 2/(β-1)`. -/
def Lm (β : ℝ) : ℝ := 6 + Le β

theorem Lp_nonneg {β : ℝ} (hβ : 1 < β) : 0 ≤ Lp β := by
  unfold Lp; have := Kc_pos hβ; nlinarith

theorem four_K_le_Le {β : ℝ} (hβ : 1 < β) : 4 + Kc β ≤ Le β := by
  unfold Le Lp; have := Kc_pos hβ; nlinarith

/-- Distance form of proportional fairness. -/
def StrongPF (P : Problem Agent X) (C : CenterSet X) (W : Population Agent) (hh : ℕ)
    (L : ℝ) : Prop :=
  ∀ S ⊆ W, hh ≤ S.card → ∀ y ∈ P.feasible, ∀ r : ℝ,
    (∀ i ∈ S, dist (P.location i) y ≤ r) → ∃ c ∈ C, dist y c ≤ L * r

theorem pf_of_bound (P : Problem Agent X) (N : Population Agent) (C : CenterSet X)
    (gamma alpha M : ℝ) (h : ℕ) (hg : 1 ≤ gamma) (ha : 1 ≤ alpha) (hM : M + 1 ≤ alpha)
    (hne : ∀ S ⊆ N, gamma * h ≤ S.card → S.Nonempty)
    (hb : ∀ S ⊆ N, gamma * h ≤ S.card → ∀ y ∈ P.feasible, ∀ r : ℝ,
      (∀ i ∈ S, dist (P.location i) y ≤ r) → ∃ c ∈ C, dist y c ≤ M * r) :
    P.SatisfiesPF N C gamma alpha h := by
  refine ⟨hg, ha, fun S hS hcard y hy => ?_⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun i => dist (P.location i) y)
    (hne S hS hcard)
  obtain ⟨c, hc, hd⟩ := hb S hS hcard y hy _ hmax
  refine ⟨i, hi, c, hc, ?_⟩
  have h0 := dist_nonneg (x := P.location i) (y := y)
  calc dist (P.location i) c ≤ dist (P.location i) y + dist y c := dist_triangle _ _ _
    _ ≤ dist (P.location i) y + M * dist (P.location i) y := by linarith
    _ = (M + 1) * dist (P.location i) y := by ring
    _ ≤ alpha * dist (P.location i) y := mul_le_mul_of_nonneg_right hM h0

/-- Invariant of a state `s` within the segment that starts at `s0`. -/
structure InSeg (P : Problem Agent X) (β : ℝ) (s0 s : DynamicState Agent X) : Prop where
  h_eq : s.h = s0.h
  hOld_eq : s.hOld = s0.hOld
  work_sup : s0.working ⊆ s.working
  sic : SIC s
  iF : ∀ G ∈ s.groups, s.serve G = P.ballCenter G ∨
    (G ∈ s.resetGroups ∧ G ∈ s0.groups ∧ s.serve G = s0.serve G)
  iA : ∀ S ⊆ s.working, s.h ≤ S.card → ¬ S ⊆ s0.working →
    ∃ x ∈ S, Cov P (Kc β) s (P.location x) (Lp β * P.ballRadius S)
  iB : ∀ G ∈ s0.groups, Cov P (Kc β) s (P.ballCenter G) (Kc β * P.ballRadius G) ∨
    (G ∈ s.groups ∧ s.serve G = s0.serve G)

/-- Facts about the state that starts a segment (after a reset, or the initialization). -/
structure SegStart (P : Problem Agent X) (s0 : DynamicState Agent X) (Cprev : CenterSet X) :
    Prop where
  gc : ∃ gs, GreedyCapture P s0.working s0.h s0.groups gs
  temp : ∀ G ∈ s0.groups, s0.serve G = P.ballCenter G ∨
    IsNearestSelectedCenter P Cprev G (s0.serve G)
  sic : SIC s0
  rg : s0.resetGroups = s0.groups

theorem inSeg_start (P : Problem Agent X) (β : ℝ) (s0 : DynamicState Agent X)
    (Cprev : CenterSet X) (H : SegStart P s0 Cprev) : InSeg P β s0 s0 where
  h_eq := rfl
  hOld_eq := rfl
  work_sup := le_rfl
  sic := H.sic
  iF := fun G hG => Or.inr ⟨H.rg ▸ hG, hG, rfl⟩
  iA := fun S hS _ hn => absurd hS hn
  iB := fun G hG => Or.inr ⟨hG, rfl⟩

theorem inSeg_step_core (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ}
    {s0 s s' : DynamicState Agent X} (I : InSeg P β s0 s) (St : InStep P β k s s')
    (hA : ∀ S ⊆ s'.working, s'.h ≤ S.card → ¬ S ⊆ s0.working →
      ∃ x ∈ S, Cov P (Kc β) s' (P.location x) (Lp β * P.ballRadius S)) :
    InSeg P β s0 s' where
  h_eq := St.h_eq.trans I.h_eq
  hOld_eq := St.hOld_eq.trans I.hOld_eq
  work_sup := I.work_sup.trans St.work_sup
  sic := St.sic I.sic
  iF := by
    intro G hG
    by_cases hGs : G ∈ s.groups
    · rcases St.mono.keep G hGs hG with h | h
      · rw [h]
        rcases I.iF G hGs with h1 | ⟨hrg, h0, h2⟩
        · exact Or.inl h1
        · by_cases hrg' : G ∈ s'.resetGroups
          · exact Or.inr ⟨hrg', h0, h2⟩
          · exact Or.inl (h ▸ St.rg_drop G hrg hrg' hG)
      · exact Or.inl h
    · exact Or.inl (St.mono.fresh G hG hGs)
  iA := hA
  iB := by
    intro G hG
    rcases I.iB G hG with hc | ⟨hGs, hsv⟩
    · exact Or.inl (cov_mono P hβ St.mono hc)
    · by_cases hG' : G ∈ s'.groups
      · rcases St.mono.keep G hGs hG' with h | h
        · exact Or.inr ⟨hG', h.trans hsv⟩
        · exact Or.inl (cov_self P hG' h)
      · obtain ⟨B, hB, hsB, hdis, hr⟩ := St.mono.replace G hGs hG'
        refine Or.inl ⟨B, hB, hsB, ?_⟩
        have := cov_replace P hβ hdis hr (P.ballCenter G)
        simpa using this

/-- Preservation along a transition that does not change the working set. -/
theorem inSeg_step_same (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ}
    {s0 s s' : DynamicState Agent X} (I : InSeg P β s0 s) (St : InStep P β k s s')
    (hw : s'.working = s.working) : InSeg P β s0 s' :=
  inSeg_step_core P hβ I St (by
    intro S hS hc hn
    rw [hw] at hS
    rw [St.h_eq] at hc
    obtain ⟨x, hx, hcov⟩ := I.iA S hS hc hn
    exact ⟨x, hx, cov_mono P hβ St.mono hcov⟩)

/-- Preservation along ValidGroupUpdate. -/
theorem inSeg_vgu (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} {a : Agent}
    {s0 s s' : DynamicState Agent X} (I : InSeg P β s0 s)
    (hV : ValidGroupUpdate P β k a s s') : InSeg P β s0 s' := by
  have St := vgu_instep P hV
  obtain ⟨_, hw, _, _, _, _, _⟩ := vgu_unfold hV
  refine inSeg_step_core P hβ I St ?_
  intro S hS hc hn
  rw [St.h_eq] at hc
  by_cases haS : a ∈ S
  · refine ⟨a, haS, ?_⟩
    have hcard : s.h ≤ s'.working.card := hc.trans (Finset.card_le_card hS)
    have hcov := vgu_cov P hβ hV hcard
    refine hcov.mono_rho ?_
    exact mul_le_mul_of_nonneg_left (localRadius_le P _ S _ a hS haS hc) (Lp_nonneg hβ)
  · have hS' : S ⊆ s.working := by
      intro i hi
      have := hS hi
      rw [hw] at this
      rcases Finset.mem_insert.1 this with rfl | h
      · exact absurd hi haS
      · exact h
    obtain ⟨x, hx, hcov⟩ := I.iA S hS' hc hn
    exact ⟨x, hx, cov_mono P hβ St.mono hcov⟩

/-- Geometry of a GreedyCapture witness. -/
theorem witness_geom (P : Problem Agent X) {G : Group Agent} {c1 y : X} {p : Agent} {r : ℝ}
    (hGne : G.Nonempty) (hc1 : c1 ∈ P.feasible)
    (hG : ∀ g ∈ G, dist (P.location g) c1 ≤ r) (hp : dist (P.location p) c1 ≤ r)
    (hpy : dist (P.location p) y ≤ r) :
    P.ballRadius G ≤ r ∧ dist c1 (P.ballCenter G) ≤ 2 * r ∧ dist y c1 ≤ 2 * r ∧
      dist y (P.ballCenter G) ≤ 4 * r := by
  have hrb : P.ballRadius G ≤ r := rb_le P G c1 r hGne hc1 hG
  obtain ⟨g0, hg0⟩ := hGne
  have h1 : dist c1 (P.ballCenter G) ≤ 2 * r := by
    calc dist c1 (P.ballCenter G) ≤ dist c1 (P.location g0) + dist (P.location g0) (P.ballCenter G) :=
          dist_triangle _ _ _
      _ ≤ r + r := by rw [dist_comm]; exact add_le_add (hG g0 hg0) ((P.ball_contains G g0 hg0).trans hrb)
      _ = 2 * r := by ring
  have h2 : dist y c1 ≤ 2 * r := by
    calc dist y c1 ≤ dist y (P.location p) + dist (P.location p) c1 := dist_triangle _ _ _
      _ ≤ r + r := by rw [dist_comm]; exact add_le_add hpy hp
      _ = 2 * r := by ring
  refine ⟨hrb, h1, h2, ?_⟩
  calc dist y (P.ballCenter G) ≤ dist y c1 + dist c1 (P.ballCenter G) := dist_triangle _ _ _
    _ ≤ 2 * r + 2 * r := add_le_add h2 h1
    _ = 4 * r := by ring

theorem not_sub_bound (P : Problem Agent X) {β : ℝ} (hβ : 1 < β)
    {s0 s : DynamicState Agent X} (I : InSeg P β s0 s)
    (S : Group Agent) (hS : S ⊆ s.working) (hc : s.h ≤ S.card) (hn : ¬ S ⊆ s0.working)
    (y : X) (hy : y ∈ P.feasible) (r : ℝ) (hr : ∀ i ∈ S, dist (P.location i) y ≤ r) :
    ∃ c ∈ s.centers, dist y c ≤ Le β * r := by
  obtain ⟨x, hx, hcov⟩ := I.iA S hS hc hn
  obtain ⟨c, hc, hd⟩ := hcov.center (Kc_pos hβ).le I.sic
  have hrb : P.ballRadius S ≤ r := rb_le P S y r ⟨x, hx⟩ hy hr
  refine ⟨c, hc, ?_⟩
  have hLp := Lp_nonneg hβ
  calc dist y c ≤ dist y (P.location x) + dist (P.location x) c := dist_triangle _ _ _
    _ ≤ r + Lp β * r := by
        rw [dist_comm]
        exact add_le_add (hr x hx) (hd.trans (mul_le_mul_of_nonneg_left hrb hLp))
    _ = Le β * r := by unfold Le; ring

/-- End-of-segment bound (Lemma 5.7, distance form): once no temporary serving centers remain. -/
theorem endSeg_strong (P : Problem Agent X) {β : ℝ} (hβ : 1 < β)
    {s0 s : DynamicState Agent X} {Cprev : CenterSet X} (H : SegStart P s0 Cprev)
    (I : InSeg P β s0 s) (hnotemp : ∀ G ∈ s.groups, s.serve G = P.ballCenter G) :
    StrongPF P s.centers s.working s.h (Le β) := by
  intro S hS hc y hy r hr
  by_cases hn : S ⊆ s0.working
  · obtain ⟨gs, hgc⟩ := H.gc
    have hh := GC.h_pos_of_gc hgc
    obtain ⟨_, hcardG, _, hfeas, _⟩ := GC.output_props hgc
    rw [I.h_eq] at hc
    obtain ⟨G, hG, p, hpS, hGr, hp⟩ := GC.cover hgc S y r hn hc hy hr
    have hGne : G.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hh (hcardG G hG))
    obtain ⟨hrb, _, _, hyG⟩ := witness_geom P hGne (hfeas G hG) hGr hp (hr p hpS)
    have hcov : Cov P (Kc β) s (P.ballCenter G) (Kc β * P.ballRadius G) := by
      rcases I.iB G hG with h | ⟨hGs, _⟩
      · exact h
      · exact cov_self P hGs (hnotemp G hGs)
    obtain ⟨c, hcC, hd⟩ := hcov.center (Kc_pos hβ).le I.sic
    refine ⟨c, hcC, ?_⟩
    have hr0 : 0 ≤ r := le_trans (P.ballRadius_nonneg G) hrb
    have hK := Kc_pos hβ
    calc dist y c ≤ dist y (P.ballCenter G) + dist (P.ballCenter G) c := dist_triangle _ _ _
      _ ≤ 4 * r + Kc β * r := add_le_add hyG (hd.trans (mul_le_mul_of_nonneg_left hrb hK.le))
      _ = (4 + Kc β) * r := by ring
      _ ≤ Le β * r := mul_le_mul_of_nonneg_right (four_K_le_Le hβ) hr0
  · exact not_sub_bound P hβ I S hS hc hn y hy r hr

/-- Mid-segment bound (Lemmas 5.8 and 5.9, distance form). -/
theorem midSeg_strong (P : Problem Agent X) {β : ℝ} (hβ : 1 < β)
    {s0 s : DynamicState Agent X} {Cprev : CenterSet X} {Wprev : Population Agent} {hold : ℕ}
    (H : SegStart P s0 Cprev) (Hprev : StrongPF P Cprev Wprev hold (Le β))
    (hW : s0.working ⊆ Wprev) (hhold : hold ≤ s0.h + 1)
    (I : InSeg P β s0 s) :
    ∀ S ⊆ s.working, s.h ≤ S.card → hold ≤ S.card → ∀ y ∈ P.feasible, ∀ r : ℝ,
      (∀ i ∈ S, dist (P.location i) y ≤ r) → ∃ c ∈ s.centers, dist y c ≤ Lm β * r := by
  intro S hS hc hcold y hy r hr
  have hLe : 0 ≤ Le β := by unfold Le; linarith [Lp_nonneg hβ]
  by_cases hn : S ⊆ s0.working
  · obtain ⟨gs, hgc⟩ := H.gc
    have hh := GC.h_pos_of_gc hgc
    obtain ⟨hsubG, hcardG, _, hfeas, _⟩ := GC.output_props hgc
    rw [I.h_eq] at hc
    obtain ⟨G, hG, p, hpS, hGr, hp⟩ := GC.cover hgc S y r hn hc hy hr
    have hGne : G.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hh (hcardG G hG))
    obtain ⟨hrb, hc1G, hyc1, hyG⟩ := witness_geom P hGne (hfeas G hG) hGr hp (hr p hpS)
    have hr0 : 0 ≤ r := le_trans (P.ballRadius_nonneg G) hrb
    have hK := Kc_pos hβ
    rcases I.iB G hG with hcov | ⟨hGs, hsv⟩
    · obtain ⟨c, hcC, hd⟩ := hcov.center hK.le I.sic
      refine ⟨c, hcC, ?_⟩
      calc dist y c ≤ dist y (P.ballCenter G) + dist (P.ballCenter G) c := dist_triangle _ _ _
        _ ≤ 4 * r + Kc β * r := add_le_add hyG (hd.trans (mul_le_mul_of_nonneg_left hrb hK.le))
        _ = (4 + Kc β) * r := by ring
        _ ≤ Lm β * r := by
            apply mul_le_mul_of_nonneg_right _ hr0
            have := four_K_le_Le hβ; unfold Lm; linarith
    · set σ := s.serve G with hσ
      have hσC : σ ∈ s.centers := I.sic G hGs
      refine ⟨σ, hσC, ?_⟩
      rcases H.temp G hG with htrue | hnear
      · rw [hsv, htrue]
        calc dist y (P.ballCenter G) ≤ 4 * r := hyG
          _ ≤ Lm β * r := by
              apply mul_le_mul_of_nonneg_right _ hr0
              unfold Lm; linarith
      · rw [hsv]
        obtain ⟨_, hmin⟩ := hnear
        by_cases hpG : p ∈ G
        · obtain ⟨c', hc'C, hd'⟩ := Hprev S (hn.trans hW) hcold y hy r hr
          have hyG2 : dist y (P.ballCenter G) ≤ 2 * r := by
            calc dist y (P.ballCenter G) ≤ dist y (P.location p) + dist (P.location p) (P.ballCenter G) :=
                  dist_triangle _ _ _
              _ ≤ r + r := by
                  rw [dist_comm]; exact add_le_add (hr p hpS) ((P.ball_contains G p hpG).trans hrb)
              _ = 2 * r := by ring
          have h1 := hmin c' hc'C
          calc dist y (s0.serve G) ≤ dist y (P.ballCenter G) + dist (P.ballCenter G) (s0.serve G) :=
                dist_triangle _ _ _
            _ ≤ 2 * r + (dist c' y + dist y (P.ballCenter G)) := by
                gcongr
                rw [dist_comm]
                exact h1.trans (dist_triangle _ _ _)
            _ ≤ 2 * r + (Le β * r + 2 * r) := by
                gcongr
                rw [dist_comm]; exact hd'
            _ = (4 + Le β) * r := by ring
            _ ≤ Lm β * r := by
                apply mul_le_mul_of_nonneg_right _ hr0
                unfold Lm; linarith
        · set T := insert p G with hT
          have hTsub : T ⊆ Wprev := by
            intro i hi
            rcases Finset.mem_insert.1 hi with rfl | h
            · exact hW (hn hpS)
            · exact hW (hsubG G hG h)
          have hTcard : hold ≤ T.card := by
            rw [hT, Finset.card_insert_of_notMem hpG]
            have := hcardG G hG
            omega
          have hTr : ∀ i ∈ T, dist (P.location i) (gs G) ≤ r := by
            intro i hi
            rcases Finset.mem_insert.1 hi with rfl | h
            · exact hp
            · exact hGr i h
          obtain ⟨c', hc'C, hd'⟩ := Hprev T hTsub hTcard (gs G) (hfeas G hG) r hTr
          have h1 := hmin c' hc'C
          calc dist y (s0.serve G) ≤ dist y (P.ballCenter G) + dist (P.ballCenter G) (s0.serve G) :=
                dist_triangle _ _ _
            _ ≤ 4 * r + (dist c' (gs G) + dist (gs G) (P.ballCenter G)) := by
                gcongr
                rw [dist_comm]
                exact h1.trans (dist_triangle _ _ _)
            _ ≤ 4 * r + (Le β * r + 2 * r) := by
                gcongr
                rw [dist_comm]; exact hd'
            _ = Lm β * r := by unfold Lm; ring
  · obtain ⟨c, hcC, hd⟩ := not_sub_bound P hβ I S hS hc hn y hy r hr
    refine ⟨c, hcC, hd.trans ?_⟩
    have hr0 : 0 ≤ r := by
      obtain ⟨i, hi⟩ := Finset.not_subset.1 hn
      exact le_trans dist_nonneg (hr i hi.1)
    apply mul_le_mul_of_nonneg_right _ hr0
    unfold Lm; linarith

end Dyn

end DynamicPFClustering


-- ===== Solutions/DPF/Arith.lean =====



noncomputable section
namespace DynamicPFClustering

namespace Dyn

/-- `ceil(n/k)` as used by the definitions. -/
def cl (k n : ℕ) : ℕ := (n + k - 1) / k

theorem le_mul_cl {k : ℕ} (hk : 0 < k) (n : ℕ) : n ≤ k * cl k n := by
  unfold cl
  have := (Nat.div_lt_iff_lt_mul hk).1 (Nat.lt_succ_self ((n + k - 1) / k))
  generalize (n + k - 1) / k = q at *
  rw [Nat.succ_mul] at this
  rw [mul_comm]
  omega

theorem mul_cl_sub_lt {k : ℕ} (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n) : k * (cl k n - 1) < n := by
  unfold cl
  have := (Nat.le_div_iff_mul_le hk).1 (le_refl ((n + k - 1) / k))
  generalize (n + k - 1) / k = q at *
  rw [Nat.mul_sub, mul_one, mul_comm]
  omega

theorem cl_mono {k : ℕ} {n n' : ℕ} (h : n ≤ n') : cl k n ≤ cl k n' := by
  unfold cl; exact Nat.div_le_div_right (by omega)

theorem cl_add {k : ℕ} (hk : 0 < k) (n : ℕ) : cl k (n + k) = cl k n + 1 := by
  unfold cl
  have : n + k + k - 1 = (n + k - 1) + k := by omega
  rw [this, Nat.add_div_right _ hk]

theorem reset_h {k : ℕ} (hk : 0 < k) (n : ℕ) : (n + k + k - 1) / k = cl k n + 1 := by
  have := cl_add hk n
  unfold cl at this ⊢
  rw [← this]

theorem cl_of_bounds {k : ℕ} (hk : 0 < k) {n q : ℕ} (h1 : k * (q - 1) < n) (h2 : n ≤ k * q) :
    cl k n = q := by
  unfold cl
  apply le_antisymm
  · rw [Nat.div_le_iff_le_mul_add_pred hk]; omega
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact Nat.zero_le _
    · rw [Nat.le_div_iff_mul_le hk]
      have : k * (q - 1) + k = k * q := by
        rw [Nat.mul_sub, mul_one]; have := Nat.le_mul_of_pos_right k hq; omega
      rw [mul_comm]; omega

theorem cl_pos {k : ℕ} (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cl k n := by
  unfold cl; rw [Nat.le_div_iff_mul_le hk]; omega

theorem cl_le_self {k : ℕ} (hk : 0 < k) (n : ℕ) : cl k n ≤ n := by
  unfold cl
  rw [Nat.div_le_iff_le_mul_add_pred hk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : n ≤ k * n := Nat.le_mul_of_pos_left n hk
    omega

theorem threshold_eq_cl {Agent : Type*} (N : Finset Agent) (k : ℕ) :
    Problem.proportionalThreshold N k = cl k N.card := rfl

/-- A disjoint family of `≥ h`-element subsets of `W` has at most `|W| / h` members. -/
theorem family_card_mul_le {Agent : Type*} [DecidableEq Agent] (fam : Finset (Finset Agent))
    (W : Finset Agent) (h : ℕ)
    (hdis : ∀ G ∈ fam, ∀ H ∈ fam, G ≠ H → Disjoint G H)
    (hsub : ∀ G ∈ fam, G ⊆ W) (hcard : ∀ G ∈ fam, h ≤ G.card) :
    fam.card * h ≤ W.card := by
  have hpd : (fam : Set (Finset Agent)).PairwiseDisjoint id := by
    intro G hG H hH hne
    exact hdis G hG H hH hne
  have h1 := Finset.card_biUnion (t := id) hpd
  have h2 : (fam.biUnion id).card ≤ W.card :=
    Finset.card_le_card (Finset.biUnion_subset.2 hsub)
  have h3 : fam.card * h ≤ ∑ u ∈ fam, (id u).card := by
    have := Finset.card_nsmul_le_sum fam (fun u => (id u).card) h (fun G hG => hcard G hG)
    simpa [smul_eq_mul] using this
  omega

end Dyn

end DynamicPFClustering

namespace DynamicPFClustering
namespace Dyn

theorem mod_succ_cases {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ((a + 1) % k = 0 ∧ a % k + 1 = k) ∨ ((a + 1) % k = a % k + 1 ∧ a % k + 1 < k) := by
  have hr := Nat.mod_lt a hk
  have hd := Nat.mod_add_div a k
  have e1 : (a + 1) % k = (a % k + 1) % k := by
    have : a + 1 = (a % k + 1) + k * (a / k) := by omega
    rw [this, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (a % k + 1) k with h | h
  · right; exact ⟨e1.trans (Nat.mod_eq_of_lt h), h⟩
  · left
    have e : a % k + 1 = k := by omega
    refine ⟨?_, e⟩
    rw [e1, e, Nat.mod_self]

theorem cl_mul {k : ℕ} (hk : 0 < k) (q : ℕ) : cl k (k * q) = q := by
  unfold cl
  rw [show k * q + k - 1 = (k - 1) + k * q by omega, Nat.add_mul_div_left _ _ hk,
    Nat.div_eq_of_lt (by omega)]
  simp

theorem cl_mul_add_one {k : ℕ} (hk : 0 < k) (q : ℕ) : cl k (k * q + 1) = q + 1 := by
  unfold cl
  rw [show k * q + 1 + k - 1 = k + k * q by omega, Nat.add_mul_div_left _ _ hk,
    Nat.div_self hk]
  ring

theorem cl_dvd_lt {k m j : ℕ} (hk : 0 < k) (hm : k ∣ m) (hj : 1 ≤ j) :
    cl k m + 1 ≤ cl k (m + j) := by
  obtain ⟨q, rfl⟩ := hm
  rw [cl_mul hk, ← cl_mul_add_one hk]
  exact cl_mono (by omega)

end Dyn
end DynamicPFClustering


-- ===== Solutions/DPF/Exec.lean =====



noncomputable section
namespace DynamicPFClustering

namespace Dyn

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- Validity of round `t` of an execution with first cycle `fc` (the body of `valid`). -/
def RoundOK (P : Problem Agent X) (β : ℝ) (k fc t : ℕ) (r : DynamicRound Agent X) : Prop :=
  if t < fc then
      r.updateKind = .insertion ∧ r.afterReset = r.before ∧
        ValidGroupUpdate P β k r.changedAgent r.before r.afterUpdate ∧ r.after = r.afterUpdate
  else IsDynamicRound P β k ((t - fc) % k = 0) r

/-- The update step of a regular round. -/
def UpdOK (P : Problem Agent X) (β : ℝ) (k : ℕ) (r : DynamicRound Agent X) : Prop :=
  (r.updateKind = .insertion ∧
      ValidGroupUpdate P β k r.changedAgent r.afterReset r.afterUpdate) ∨
   (r.updateKind = .deletion ∧
      BufferedDeletion r.changedAgent r.afterReset r.afterUpdate)

theorem round_cases {P : Problem Agent X} {β : ℝ} {k fc t : ℕ} {r : DynamicRound Agent X}
    (H : RoundOK P β k fc t r) :
    (t < fc ∧ r.updateKind = .insertion ∧ r.afterReset = r.before ∧
        ValidGroupUpdate P β k r.changedAgent r.before r.afterUpdate ∧ r.after = r.afterUpdate) ∨
    (fc ≤ t ∧ (t - fc) % k = 0 ∧ CycleReset P k r.before r.afterReset ∧ UpdOK P β k r ∧
        GradualReplacement P r.afterUpdate r.after) ∨
    (fc ≤ t ∧ (t - fc) % k ≠ 0 ∧ r.afterReset = r.before ∧ UpdOK P β k r ∧
        GradualReplacement P r.afterUpdate r.after) := by
  unfold RoundOK at H
  split_ifs at H with ht
  · exact Or.inl ⟨ht, H⟩
  · obtain ⟨hR, hU, hG⟩ := H
    rcases hR with ⟨hs, hc⟩ | ⟨hs, hc⟩
    · exact Or.inr (Or.inl ⟨by omega, hs, hc, hU, hG⟩)
    · exact Or.inr (Or.inr ⟨by omega, hs, hc, hU, hG⟩)

theorem upd_instep (P : Problem Agent X) {β : ℝ} {k : ℕ} {r : DynamicRound Agent X}
    (H : UpdOK P β k r) : InStep P β k r.afterReset r.afterUpdate := by
  rcases H with ⟨_, hV⟩ | ⟨_, hD⟩
  · exact vgu_instep P hV
  · exact bd_instep P hD

theorem instep_trivial (P : Problem Agent X) (β : ℝ) (k : ℕ) (s : DynamicState Agent X) :
    InStep P β k s s :=
  ⟨⟨fun _ _ _ => Or.inl rfl, fun _ hG hG' => absurd hG hG', fun _ hG hG' => absurd hG hG'⟩,
    rfl, rfl, le_rfl, le_rfl, fun _ _ h => absurd ‹_› h, id, id, by simp⟩

/-- Centers and recourse across one round. -/
theorem round_centers (P : Problem Agent X) {β : ℝ} {k fc t : ℕ} {r : DynamicRound Agent X}
    (H : RoundOK P β k fc t r) (hC : P.IsCenterSolution r.before.centers k) :
    P.IsCenterSolution r.after.centers k ∧ RecourseAtMost 2 r.before.centers r.after.centers := by
  rcases round_cases H with ⟨_, _, hR, hV, hA⟩ | ⟨_, _, hR, hU, hG⟩ | ⟨_, _, hR, hU, hG⟩
  · have St := vgu_instep P hV
    rw [hA]
    exact ⟨St.centers hC, recourse_two St.recourse (by simp)⟩
  · have S1 := upd_instep P hU
    have S2 : InStep P β k r.afterUpdate r.after := gr_instep P hG
    have hc : r.afterReset.centers = r.before.centers := hR.2.2.2.2.2.1
    rw [← hc] at hC ⊢
    exact ⟨S2.centers (S1.centers hC), recourse_two S1.recourse S2.recourse⟩
  · have S1 := upd_instep P hU
    have S2 : InStep P β k r.afterUpdate r.after := gr_instep P hG
    rw [hR] at S1
    exact ⟨S2.centers (S1.centers hC), recourse_two S1.recourse S2.recourse⟩

theorem exec_roundOK {P : Problem Agent X} {mode : DynamicMode} {k : ℕ}
    (E : DynamicExecution P mode k) (t : ℕ) :
    RoundOK P E.beta k E.firstCycle t (E.round t) := E.valid t

theorem init_centers {P : Problem Agent X} {k : ℕ} {s : DynamicState Agent X}
    (H : IsDynamicInitialization P k s) : P.IsCenterSolution s.centers k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := H
  exact h

theorem exec_centers {P : Problem Agent X} {mode : DynamicMode} {k : ℕ}
    (E : DynamicExecution P mode k) :
    ∀ t, P.IsCenterSolution (E.round t).before.centers k ∧
      P.IsCenterSolution (E.round t).after.centers k ∧
      RecourseAtMost 2 (E.round t).before.centers (E.round t).after.centers := by
  intro t
  induction t with
  | zero =>
    have h0 := init_centers E.initial
    exact ⟨h0, round_centers P (exec_roundOK E 0) h0⟩
  | succ n ih =>
    have h1 : P.IsCenterSolution (E.round (n+1)).before.centers k := by
      rw [E.continuous n]; exact ih.2.1
    exact ⟨h1, round_centers P (exec_roundOK E (n+1)) h1⟩

/-! ### Temporary serving centers -/

def NoTemp (P : Problem Agent X) (s : DynamicState Agent X) : Prop :=
  ∀ G ∈ s.groups, s.serve G = P.ballCenter G

theorem noTemp_step {P : Problem Agent X} {β : ℝ} {k : ℕ} {s s' : DynamicState Agent X}
    (St : InStep P β k s s') (h : NoTemp P s) : NoTemp P s' := by
  intro G hG
  by_cases hG0 : G ∈ s.groups
  · rcases St.mono.keep G hG0 hG with e | e
    · rw [e]; exact h G hG0
    · exact e
  · exact St.mono.fresh G hG hG0

theorem prog_step {P : Problem Agent X} {β : ℝ} {k : ℕ} {s s' : DynamicState Agent X}
    (St : InStep P β k s s') {j n : ℕ}
    (h : NoTemp P s ∨ s.resetGroups.card + j ≤ n) :
    NoTemp P s' ∨ s'.resetGroups.card + j ≤ n := by
  rcases h with h | h
  · exact Or.inl (noTemp_step St h)
  · exact Or.inr (le_trans (by have := Finset.card_le_card St.rg_sub; omega) h)

theorem prog_gr {P : Problem Agent X} {β : ℝ} {s0 s s' : DynamicState Agent X}
    (I : InSeg P β s0 s) (hG : GradualReplacement P s s') {j n : ℕ}
    (h : NoTemp P s ∨ s.resetGroups.card + j ≤ n) :
    NoTemp P s' ∨ s'.resetGroups.card + (j + 1) ≤ n := by
  have St : InStep P β 0 s s' := gr_instep P hG
  rcases h with h | h
  · exact Or.inl (noTemp_step St h)
  obtain ⟨_, _, _, _, _, _, hcase⟩ := hG
  rcases hcase with ⟨hemp, he⟩ | ⟨G, hGm, hrg, _, _, _⟩
  · left
    rw [he]
    intro G hG
    rcases I.iF G hG with e | ⟨hr, _, _⟩
    · exact e
    · exfalso
      have : G ∈ s.resetGroups ∩ s.groups := Finset.mem_inter.2 ⟨hr, hG⟩
      rw [hemp] at this; simp at this
  · right
    rw [hrg, Finset.card_erase_of_mem (Finset.mem_inter.1 hGm).1]
    have := Finset.card_pos.2 ⟨G, (Finset.mem_inter.1 hGm).1⟩
    omega

theorem noTemp_of_prog {P : Problem Agent X} {β : ℝ} {s0 s : DynamicState Agent X}
    (I : InSeg P β s0 s) {n k : ℕ} (hn : n ≤ k)
    (h : NoTemp P s ∨ s.resetGroups.card + k ≤ n) : NoTemp P s := by
  rcases h with h | h
  · exact h
  intro G hG
  rcases I.iF G hG with e | ⟨hr, _, _⟩
  · exact e
  · have := Finset.card_pos.2 ⟨G, hr⟩; omega

/-! ### Group-family facts (used for the `k`-center bound) -/

structure GF (g0 : GroupFamily Agent) (m : ℕ) (g : GroupFamily Agent) (W : Population Agent)
    (h : ℕ) (c : Prop) (j : ℕ) : Prop where
  disj : ∀ G ∈ g, ∀ H ∈ g, G ≠ H → Disjoint G H
  gsub : ∀ G ∈ g, G ⊆ W
  big : c → ∀ G ∈ g, h ≤ G.card
  gcount : g.card ≤ g0.card + j
  wcount : W.card ≤ m + j

theorem gf_same {g0 : GroupFamily Agent} {m : ℕ} {g : GroupFamily Agent} {W : Population Agent}
    {h : ℕ} {c : Prop} {j j' : ℕ} (G : GF g0 m g W h c j) (hj : j ≤ j') : GF g0 m g W h c j' :=
  ⟨G.disj, G.gsub, G.big, by have := G.gcount; omega, by have := G.wcount; omega⟩

theorem gf_weaken {g0 : GroupFamily Agent} {m : ℕ} {g : GroupFamily Agent} {W : Population Agent}
    {h : ℕ} {c c' : Prop} {j : ℕ} (G : GF g0 m g W h c j) (hc : c' → c) : GF g0 m g W h c' j :=
  ⟨G.disj, G.gsub, fun h' => G.big (hc h'), G.gcount, G.wcount⟩

theorem gf_ins {g0 : GroupFamily Agent} {m : ℕ} {g : GroupFamily Agent} {W : Population Agent}
    {h : ℕ} {c : Prop} {j : ℕ} (G : GF g0 m g W h c j) {B : Group Agent} {W' : Population Agent}
    (g' : GroupFamily Agent) (hsub : g' ⊆ insert B g) (hdisB : ∀ H ∈ g', H ≠ B → Disjoint H B)
    (hB : B ⊆ W') (hW : W ⊆ W') (hWc : W'.card ≤ W.card + 1) (hBc : c → h ≤ B.card) :
    GF g0 m g' W' h c (j + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G1 h1 G2 h2 hne
    by_cases e1 : G1 = B
    · subst e1; exact (hdisB G2 h2 (Ne.symm hne)).symm
    by_cases e2 : G2 = B
    · subst e2; exact hdisB G1 h1 hne
    have m1 := Finset.mem_insert.1 (hsub h1)
    have m2 := Finset.mem_insert.1 (hsub h2)
    exact G.disj G1 (m1.resolve_left e1) G2 (m2.resolve_left e2) hne
  · intro G1 h1
    rcases Finset.mem_insert.1 (hsub h1) with e | e
    · rw [e]; exact hB
    · exact (G.gsub G1 e).trans hW
  · intro hc G1 h1
    rcases Finset.mem_insert.1 (hsub h1) with e | e
    · rw [e]; exact hBc hc
    · exact G.big hc G1 e
  · have := Finset.card_le_card hsub
    have := Finset.card_insert_le B g
    have := G.gcount
    omega
  · have := G.wcount; omega

theorem gf_vgu (P : Problem Agent X) {β : ℝ} {k : ℕ} {a : Agent} {s s' : DynamicState Agent X}
    (hV : ValidGroupUpdate P β k a s s') {g0 : GroupFamily Agent} {m : ℕ} {c : Prop} {j : ℕ}
    (G : GF g0 m s.groups s.working s.h c j) (hc : c → s.h ≤ s'.working.card) :
    GF g0 m s'.groups s'.working s'.h c (j + 1) := by
  obtain ⟨_, hw, _, hh, _, _, hcase⟩ := vgu_unfold hV
  rw [hh]
  set B := P.localBall s'.working s.h a with hB
  have hBW : B ⊆ s'.working := P.localBall_subset _ _ _
  have haW : a ∈ s'.working := by rw [hw]; exact Finset.mem_insert_self _ _
  have hWW : s.working ⊆ s'.working := by rw [hw]; exact Finset.subset_insert _ _
  have hWc : s'.working.card ≤ s.working.card + 1 := by rw [hw]; exact Finset.card_insert_le _ _
  have hBc : c → s.h ≤ B.card := fun h' => P.localBall_card _ _ _ haW (hc h')
  rcases hcase with ⟨hov0, hg, _⟩ | ⟨_, Gs, _, _, hc2⟩
  · rw [hg]
    refine gf_ins G _ le_rfl ?_ hBW hWW hWc hBc
    intro H hH hne
    rcases Finset.mem_insert.1 hH with e | e
    · exact absurd e hne
    · by_contra hd
      have : H ∈ s.groups.filter (fun G => ¬ Disjoint G B) := Finset.mem_filter.2 ⟨e, hd⟩
      rw [hov0] at this; simp at this
  · rcases hc2 with ⟨_, hg, _⟩ | ⟨_, hg, _⟩
    · rw [hg]
      refine gf_ins G _ (Finset.insert_subset_insert _ Finset.sdiff_subset) ?_ hBW hWW hWc hBc
      intro H hH hne
      rcases Finset.mem_insert.1 hH with e | e
      · exact absurd e hne
      · obtain ⟨e1, e2⟩ := Finset.mem_sdiff.1 e
        by_contra hd
        exact e2 (Finset.mem_filter.2 ⟨e1, hd⟩)
    · rw [hg]
      exact ⟨G.disj, fun G1 h1 => (G.gsub G1 h1).trans hWW, G.big,
        by have := G.gcount; omega, by have := G.wcount; omega⟩

theorem count_le {g0 : GroupFamily Agent} {m : ℕ} {g : GroupFamily Agent} {W : Population Agent}
    {h : ℕ} {c : Prop} {j k : ℕ} (G : GF g0 m g W h c j)
    (H1 : c → 1 ≤ h ∧ m + j ≤ k * h) (H2 : ¬ c → g0.card = 0 ∧ j ≤ k) : g.card ≤ k := by
  by_cases hc : c
  · obtain ⟨h1, h2⟩ := H1 hc
    have := family_card_mul_le g W h G.disj G.gsub (G.big hc)
    have h3 : g.card * h ≤ k * h := by have := G.wcount; linarith
    exact Nat.le_of_mul_le_mul_right h3 h1
  · obtain ⟨h1, h2⟩ := H2 hc
    have := G.gcount; omega

end Dyn

end DynamicPFClustering


-- ===== Solutions/DPF/Inv.lean =====



noncomputable section
namespace DynamicPFClustering

namespace Dyn

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- The master invariant at the state `st` before round `t`, with segment data. -/
structure MIw (P : Problem Agent X) (β : ℝ) (k : ℕ) (mode : DynamicMode) (fc t : ℕ)
    (st s0 : DynamicState Agent X) (Cprev : CenterSet X) (Wprev : Population Agent)
    (hold j : ℕ) : Prop where
  seg : SegStart P s0 Cprev
  prev : StrongPF P Cprev Wprev hold (Le β)
  wprev : s0.working ⊆ Wprev
  hold_le : hold ≤ s0.h + 1
  inseg : InSeg P β s0 st
  centers : P.IsCenterSolution st.centers k
  pop_sub : st.population ⊆ st.working
  prog : NoTemp P st ∨ st.resetGroups.card + j ≤ s0.groups.card
  g0_le : s0.groups.card ≤ k
  timing : (t ≤ fc ∧ j = t ∧ NoTemp P st ∧ s0.h = cl k s0.working.card ∧
      s0.working.card ≤ st.population.card ∧ s0.h ≤ s0.working.card ∧
      s0.working.card + fc ≤ k * s0.h) ∨
    (fc < t ∧ j = (t - fc - 1) % k + 1 ∧ s0.h = cl k s0.working.card + 1 ∧
      s0.working.card ≤ st.population.card + j)
  incr : mode = .incremental → st.population.card = s0.working.card + j ∧ hold ≤ s0.h ∧
      (t ≤ fc → fc = k * s0.h - s0.working.card) ∧ (fc < t → k ∣ s0.working.card)
  gf : GF s0.groups s0.working.card st.groups st.working st.h (t ≤ fc ∨ s0.groups.Nonempty) j

def MI (P : Problem Agent X) (β : ℝ) (k : ℕ) (mode : DynamicMode) (fc t : ℕ)
    (st : DynamicState Agent X) : Prop :=
  ∃ s0 Cprev Wprev hold j, MIw P β k mode fc t st s0 Cprev Wprev hold j

/-! ### Helpers -/

theorem h_le_m {P : Problem Agent X} {β : ℝ} {k : ℕ} {mode : DynamicMode} {fc t : ℕ}
    {st s0 : DynamicState Agent X} {Cprev : CenterSet X} {Wprev : Population Agent} {hold j : ℕ}
    (H : MIw P β k mode fc t st s0 Cprev Wprev hold j) (hc : t ≤ fc ∨ s0.groups.Nonempty) :
    s0.h ≤ s0.working.card := by
  rcases hc with hc | ⟨G, hG⟩
  · rcases H.timing with h | h
    · exact h.2.2.2.2.2.1
    · omega
  · obtain ⟨gs, hgc⟩ := H.seg.gc
    obtain ⟨hsub, hcard, _⟩ := GC.output_props hgc
    exact (hcard G hG).trans (Finset.card_le_card (hsub G hG))

theorem hc_of {P : Problem Agent X} {β : ℝ} {k : ℕ} {mode : DynamicMode} {fc t : ℕ}
    {st s0 : DynamicState Agent X} {Cprev : CenterSet X} {Wprev : Population Agent} {hold j : ℕ}
    (H : MIw P β k mode fc t st s0 Cprev Wprev hold j) {W' : Population Agent}
    (hW : st.working ⊆ W') : (t ≤ fc ∨ s0.groups.Nonempty) → st.h ≤ W'.card := by
  intro hc
  rw [H.inseg.h_eq]
  exact (h_le_m H hc).trans
    ((Finset.card_le_card H.inseg.work_sup).trans (Finset.card_le_card hW))

theorem inseg_upd (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} {s0 : DynamicState Agent X}
    {r : DynamicRound Agent X} (I : InSeg P β s0 r.afterReset) (H : UpdOK P β k r) :
    InSeg P β s0 r.afterUpdate := by
  rcases H with ⟨_, hV⟩ | ⟨_, hD⟩
  · exact inSeg_vgu P hβ I hV
  · exact inSeg_step_same P hβ I (bd_instep (k := k) P hD) hD.2.1

theorem gr_facts {P : Problem Agent X} {s s' : DynamicState Agent X}
    (hG : GradualReplacement P s s') :
    s'.population = s.population ∧ s'.working = s.working ∧ s'.groups = s.groups ∧ s'.h = s.h :=
  ⟨hG.1, hG.2.1, hG.2.2.2.1, hG.2.2.2.2.1⟩

theorem inseg_gr (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {s0 s s' : DynamicState Agent X}
    (I : InSeg P β s0 s) (hG : GradualReplacement P s s') : InSeg P β s0 s' :=
  inSeg_step_same P hβ I (gr_instep (k := 0) P hG) (gr_facts hG).2.1

theorem upd_pop {P : Problem Agent X} {β : ℝ} {k : ℕ} {r : DynamicRound Agent X}
    (H : UpdOK P β k r) (hsub : r.afterReset.population ⊆ r.afterReset.working) :
    r.afterUpdate.population ⊆ r.afterUpdate.working ∧
    r.afterReset.working ⊆ r.afterUpdate.working ∧
    ((r.updateKind = .insertion ∧
        r.afterUpdate.population.card = r.afterReset.population.card + 1) ∨
     (r.updateKind = .deletion ∧
        r.afterUpdate.population.card + 1 = r.afterReset.population.card)) := by
  rcases H with ⟨hk, hV⟩ | ⟨hk, hD⟩
  · obtain ⟨⟨ha, hp⟩, hw, _⟩ := vgu_unfold hV
    refine ⟨?_, by rw [hw]; exact Finset.subset_insert _ _, Or.inl ⟨hk, ?_⟩⟩
    · rw [hp, hw]; exact Finset.insert_subset_insert _ hsub
    · rw [hp, Finset.card_insert_of_notMem ha]
  · obtain ⟨⟨hd, hp⟩, hw, _⟩ := hD
    refine ⟨?_, by rw [hw], Or.inr ⟨hk, ?_⟩⟩
    · rw [hp, hw]; exact (Finset.erase_subset _ _).trans hsub
    · rw [hp, Finset.card_erase_of_mem hd]
      have := Finset.card_pos.2 ⟨_, hd⟩
      omega

theorem gf_upd (P : Problem Agent X) {β : ℝ} {k : ℕ} {r : DynamicRound Agent X}
    (H : UpdOK P β k r) {g0 : GroupFamily Agent} {m : ℕ} {c : Prop} {j : ℕ}
    (G : GF g0 m r.afterReset.groups r.afterReset.working r.afterReset.h c j)
    (hc : c → r.afterReset.h ≤ r.afterUpdate.working.card) :
    GF g0 m r.afterUpdate.groups r.afterUpdate.working r.afterUpdate.h c (j + 1) := by
  rcases H with ⟨_, hV⟩ | ⟨_, hD⟩
  · exact gf_vgu P hV G hc
  · obtain ⟨_, hw, _, hg, _, _, _, hh, _⟩ := hD
    rw [hw, hg, hh]
    exact gf_same G (by omega)

/-! ### Prefix rounds -/

theorem mi_prefix (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} {mode : DynamicMode}
    {fc t : ℕ} {r : DynamicRound Agent X} {s0 : DynamicState Agent X} {Cprev : CenterSet X}
    {Wprev : Population Agent} {hold j : ℕ}
    (H : MIw P β k mode fc t r.before s0 Cprev Wprev hold j)
    (ht : t < fc) (hV : ValidGroupUpdate P β k r.changedAgent r.before r.afterUpdate)
    (hA : r.after = r.afterUpdate) :
    MIw P β k mode fc (t + 1) r.after s0 Cprev Wprev hold (j + 1) := by
  rw [hA]
  have St := vgu_instep (k := k) P hV
  obtain ⟨⟨ha, hp⟩, hw, _⟩ := vgu_unfold hV
  have hpc : r.afterUpdate.population.card = r.before.population.card + 1 := by
    rw [hp, Finset.card_insert_of_notMem ha]
  have hWW : r.before.working ⊆ r.afterUpdate.working := St.work_sup
  rcases H.timing with ⟨_, hj, hNT, hh0, hm, hhm, hfc⟩ | ⟨hlt, _⟩
  swap; · omega
  refine ⟨H.seg, H.prev, H.wprev, H.hold_le, inSeg_vgu P hβ H.inseg hV, St.centers H.centers,
    ?_, Or.inl (noTemp_step St hNT), H.g0_le, ?_, ?_, ?_⟩
  · rw [hp, hw]; exact Finset.insert_subset_insert _ H.pop_sub
  · left
    exact ⟨by omega, by omega, noTemp_step St hNT, hh0, by omega, hhm, hfc⟩
  · intro hmode
    obtain ⟨h1, h2, h3, _⟩ := H.incr hmode
    exact ⟨by omega, h2, fun _ => h3 (by omega), fun h => absurd h (by omega)⟩
  · have G1 := gf_weaken H.gf (c' := t + 1 ≤ fc ∨ s0.groups.Nonempty)
      (fun h => h.imp (fun h => by omega) id)
    exact gf_vgu P hV G1 (fun hc => hc_of H hWW (hc.imp (fun h => by omega) id))

/-! ### Regular (non-reset) rounds -/

theorem mi_regular (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} (hk : 0 < k)
    {mode : DynamicMode}
    {fc t : ℕ} {r : DynamicRound Agent X} {s0 : DynamicState Agent X} {Cprev : CenterSet X}
    {Wprev : Population Agent} {hold j : ℕ}
    (H : MIw P β k mode fc t r.before s0 Cprev Wprev hold j)
    (hfc : fc ≤ t) (hmod : (t - fc) % k ≠ 0) (hR : r.afterReset = r.before)
    (hU : UpdOK P β k r) (hG : GradualReplacement P r.afterUpdate r.after)
    (hins : mode = .incremental → r.updateKind = .insertion) :
    MIw P β k mode fc (t + 1) r.after s0 Cprev Wprev hold (j + 1) := by
  rw [← hR] at H
  have S1 := upd_instep P hU
  have S2 : InStep P β k r.afterUpdate r.after := gr_instep P hG
  have I1 := inseg_upd P hβ H.inseg hU
  obtain ⟨hpsub, hWW, hpc⟩ := upd_pop hU H.pop_sub
  obtain ⟨gp, gw, gg, gh⟩ := gr_facts hG
  rcases H.timing with ⟨hle, _⟩ | ⟨hlt, hj, hh0, hm⟩
  · exfalso; apply hmod; rw [show t - fc = 0 by omega, Nat.zero_mod]
  have hmc := mod_succ_cases hk (t - fc - 1)
  rw [show t - fc - 1 + 1 = t - fc by omega] at hmc
  rcases hmc with ⟨h0, _⟩ | ⟨hstep, _⟩
  · exact absurd h0 hmod
  refine ⟨H.seg, H.prev, H.wprev, H.hold_le, inseg_gr P hβ I1 hG,
    S2.centers (S1.centers H.centers), by rw [gp, gw]; exact hpsub,
    prog_gr I1 hG (prog_step S1 H.prog), H.g0_le, ?_, ?_, ?_⟩
  · right
    refine ⟨by omega, ?_, hh0, ?_⟩
    · rw [show t + 1 - fc - 1 = t - fc by omega, hstep, hj]
    · rw [gp]; rcases hpc with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  · intro hmode
    obtain ⟨h1, h2, _, h4⟩ := H.incr hmode
    have hpc' : r.afterUpdate.population.card = r.afterReset.population.card + 1 := by
      rcases hpc with ⟨_, e⟩ | ⟨e, _⟩
      · exact e
      · have := hins hmode; rw [e] at this; exact absurd this (by simp)
    exact ⟨by rw [gp]; omega, h2, fun h => absurd h (by omega), fun _ => h4 hlt⟩
  · have G1 := gf_weaken H.gf (c' := t + 1 ≤ fc ∨ s0.groups.Nonempty)
      (fun h => h.imp (fun h => by omega) id)
    have G2 := gf_upd P hU G1 (fun hc => hc_of H hWW (hc.imp (fun h => by omega) id))
    rw [gw, gg, gh]
    exact G2

/-! ### Reset rounds -/

theorem mi_reset (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} (hk : 0 < k)
    {mode : DynamicMode}
    {fc t : ℕ} {r : DynamicRound Agent X} {s0 : DynamicState Agent X} {Cprev : CenterSet X}
    {Wprev : Population Agent} {hold j : ℕ}
    (H : MIw P β k mode fc t r.before s0 Cprev Wprev hold j)
    (hfc : fc ≤ t) (hmod : (t - fc) % k = 0) (hCR : CycleReset P k r.before r.afterReset)
    (hU : UpdOK P β k r) (hG : GradualReplacement P r.afterUpdate r.after)
    (hins : mode = .incremental → r.updateKind = .insertion) :
    MIw P β k mode fc (t + 1) r.after r.afterReset r.before.centers r.before.working
      r.before.h 1 := by
  obtain ⟨hpop, hwork, _, _, hh, hcent, gs, hgc, hrg, hnear⟩ := hCR
  have hRw : r.afterReset.working.card = r.before.population.card := by rw [hwork]
  have hRh : r.afterReset.h = cl k r.before.population.card + 1 := hh.trans (reset_h hk _)
  -- the old segment ends without temporary centers
  have hjk : t ≤ fc ∨ j = k := by
    rcases H.timing with h | ⟨hlt, hj, _⟩
    · exact Or.inl h.1
    · right
      have hmc := mod_succ_cases hk (t - fc - 1)
      rw [show t - fc - 1 + 1 = t - fc by omega] at hmc
      rcases hmc with ⟨_, e⟩ | ⟨e, _⟩
      · omega
      · omega
  have hNT : NoTemp P r.before := by
    rcases H.timing with h | ⟨hlt, _⟩
    · exact h.2.2.1
    · rcases hjk with h | h
      · omega
      · rw [h] at H; exact noTemp_of_prog H.inseg H.g0_le H.prog
  have prevS := endSeg_strong P hβ H.seg H.inseg hNT
  have seg' : SegStart P r.afterReset r.before.centers :=
    ⟨⟨gs, hgc⟩, fun G hG => Or.inr (hnear G hG),
      fun G hG => by rw [hcent]; exact (hnear G hG).1, hrg⟩
  have I0 := inSeg_start P β r.afterReset _ seg'
  have I1 := inseg_upd P hβ I0 hU
  have S1 := upd_instep P hU
  have S2 : InStep P β k r.afterUpdate r.after := gr_instep P hG
  have hRsub : r.afterReset.population ⊆ r.afterReset.working := by rw [hpop, hwork]
  obtain ⟨hpsub, hWW, hpc⟩ := upd_pop hU hRsub
  obtain ⟨gp, gw, gg, gh⟩ := gr_facts hG
  have hRp : r.afterReset.population.card = r.before.population.card := by rw [hpop]
  obtain ⟨hsubG, hcardG, hdisG, _⟩ := GC.output_props hgc
  -- bounds on the old threshold
  have hold_bd : s0.h ≤ cl k s0.working.card + 1 ∧ s0.working.card ≤ r.before.population.card + k := by
    rcases H.timing with ⟨_, _, _, h1, h2, _⟩ | ⟨_, hj, h1, h2⟩
    · exact ⟨by omega, by omega⟩
    · have := Nat.mod_lt (t - fc - 1) hk
      exact ⟨by omega, by omega⟩
  have hcl : cl k s0.working.card ≤ cl k r.before.population.card + 1 := by
    rw [← cl_add hk]; exact cl_mono hold_bd.2
  have hbh : r.before.h = s0.h := H.inseg.h_eq
  refine ⟨seg', prevS, by rw [hwork]; exact H.pop_sub, by omega, inseg_gr P hβ I1 hG, ?_,
    by rw [gp, gw]; exact hpsub, ?_, ?_, ?_, ?_, ?_⟩
  · have hC : P.IsCenterSolution r.afterReset.centers k := by rw [hcent]; exact H.centers
    exact S2.centers (S1.centers hC)
  · have h0 : NoTemp P r.afterReset ∨ r.afterReset.resetGroups.card + 0 ≤ r.afterReset.groups.card := Or.inr (by rw [hrg]; simp)
    exact prog_gr I1 hG (prog_step S1 h0)
  · have h1 := family_card_mul_le r.afterReset.groups r.afterReset.working r.afterReset.h hdisG hsubG hcardG
    have h2 := le_mul_cl hk r.before.population.card
    rw [hRw, hRh] at h1
    have h3 : r.afterReset.groups.card * (cl k r.before.population.card + 1) ≤ k * (cl k r.before.population.card + 1) := by nlinarith
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  · right
    refine ⟨by omega, ?_, by rw [hRw]; exact hRh, ?_⟩
    · rw [show t + 1 - fc - 1 = t - fc by omega, hmod]
    · rw [gp, hRw]; rcases hpc with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  · intro hmode
    obtain ⟨h1, h2, h3, h4⟩ := H.incr hmode
    have hpc' : r.afterUpdate.population.card = r.afterReset.population.card + 1 := by
      rcases hpc with ⟨_, e⟩ | ⟨e, _⟩
      · exact e
      · have := hins hmode; rw [e] at this; exact absurd this (by simp)
    refine ⟨by rw [gp, hRw]; omega, ?_, fun h => absurd h (by omega), fun _ => ?_⟩
    · rw [hbh, hRh]
      have : cl k s0.working.card ≤ cl k r.before.population.card := cl_mono (by omega)
      omega
    · rw [hRw]
      rcases H.timing with ⟨hle, hj, _, _, _, _, hmk⟩ | ⟨hlt, _⟩
      · have e3 := h3 hle
        refine ⟨s0.h, ?_⟩
        generalize k * s0.h = K at *
        omega
      · rcases hjk with h | h
        · omega
        · rw [show r.before.population.card = s0.working.card + k by omega]
          exact Nat.dvd_add (h4 hlt) (dvd_refl k)
  · have G0 : GF r.afterReset.groups r.afterReset.working.card r.afterReset.groups r.afterReset.working r.afterReset.h
        (t + 1 ≤ fc ∨ r.afterReset.groups.Nonempty) 0 :=
      ⟨hdisG, hsubG, fun _ => hcardG, by omega, by omega⟩
    have G2 := gf_upd P hU G0 (by
      rintro (h | ⟨G, hG⟩)
      · omega
      · exact (hcardG G hG).trans ((Finset.card_le_card (hsubG G hG)).trans
          (Finset.card_le_card hWW)))
    rw [gw, gg, gh]
    exact G2

/-! ### Combined step, initialization -/

theorem mi_step (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} (hk : 0 < k)
    {mode : DynamicMode} {fc t : ℕ} {r : DynamicRound Agent X}
    (H : MI P β k mode fc t r.before) (Hr : RoundOK P β k fc t r)
    (hins : mode = .incremental → r.updateKind = .insertion) :
    MI P β k mode fc (t + 1) r.after := by
  obtain ⟨s0, Cprev, Wprev, hold, j, H⟩ := H
  rcases round_cases Hr with ⟨ht, _, _, hV, hA⟩ | ⟨hfc, hmod, hCR, hU, hG⟩ |
      ⟨hfc, hmod, hR, hU, hG⟩
  · exact ⟨_, _, _, _, _, mi_prefix P hβ H ht hV hA⟩
  · exact ⟨_, _, _, _, _, mi_reset P hβ hk H hfc hmod hCR hU hG hins⟩
  · exact ⟨_, _, _, _, _, mi_regular P hβ hk H hfc hmod hR hU hG hins⟩

theorem mi_init (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} (hk : 0 < k)
    {mode : DynamicMode} {fc : ℕ} {s : DynamicState Agent X}
    (H : IsDynamicInitialization P k s) (hne : s.population.Nonempty)
    (hfc1 : mode = .incremental → fc = k * s.h - s.population.card)
    (hfc2 : mode = .fullyDynamic → fc = 0) :
    MI P β k mode fc 0 s := by
  obtain ⟨hw, _, hh, _, gs, hgc, hrg, hsv, hsc, hC⟩ := H
  have hgc' : GreedyCapture P s.working s.h s.groups gs := by rw [hw]; exact hgc
  obtain ⟨hsubG, hcardG, hdisG, _⟩ := GC.output_props hgc'
  have hh1 := GC.h_pos_of_gc hgc
  have hm : s.working.card = s.population.card := by rw [hw]
  have hhc : s.h = cl k s.working.card := by rw [hm, hh]; rfl
  have hle := le_mul_cl hk s.working.card
  have hself := cl_le_self hk s.working.card
  have hNT : NoTemp P s := hsv
  have seg : SegStart P s s.centers :=
    ⟨⟨gs, hgc'⟩, fun G hG => Or.inl (hsv G hG),
      fun G hG => hsc (Finset.mem_image_of_mem _ hG), hrg⟩
  have I0 := inSeg_start P β s _ seg
  have hfcb : s.working.card + fc ≤ k * s.h := by
    rw [hhc]
    cases mode with
    | incremental => rw [hfc1 rfl, hhc, hm]; rw [hm] at hle; omega
    | fullyDynamic => rw [hfc2 rfl]; omega
  refine ⟨s, s.centers, s.working, s.h, 0, seg, endSeg_strong P hβ seg I0 hNT, le_rfl,
    by omega, I0, hC, by rw [hw], Or.inl hNT, ?_, ?_, ?_, ?_⟩
  · have h1 := family_card_mul_le s.groups s.working s.h hdisG hsubG hcardG
    rw [← hhc] at hle
    have h3 : s.groups.card * s.h ≤ k * s.h := by omega
    exact Nat.le_of_mul_le_mul_right h3 hh1
  · left
    exact ⟨Nat.zero_le _, rfl, hNT, hhc, by omega, by omega, hfcb⟩
  · intro hmode
    exact ⟨by omega, le_rfl, fun _ => by rw [hfc1 hmode, hm], fun h => absurd h (by omega)⟩
  · exact ⟨hdisG, hsubG, fun _ => hcardG, by omega, by omega⟩

theorem exec_MI {P : Problem Agent X} {mode : DynamicMode} {k : ℕ}
    (E : DynamicExecution P mode k) (hβ : 1 < E.beta)
    (hne : (E.round 0).before.population.Nonempty) :
    ∀ t, MI P E.beta k mode E.firstCycle t (E.round t).before := by
  intro t
  induction t with
  | zero => exact mi_init P hβ E.k_pos E.initial hne E.prefix_length E.fully_starts_immediately
  | succ n ih =>
    rw [E.continuous n]
    exact mi_step P hβ E.k_pos ih (exec_roundOK E n) (E.mode_updates n)

/-! ### Proportional fairness from the invariant -/

theorem Lm_two : Lm (2 : ℝ) = 17 := by
  unfold Lm Le Lp Kc; norm_num

theorem pf_incr (P : Problem Agent X) {k : ℕ} (hk : 0 < k) {fc t : ℕ}
    {st s0 : DynamicState Agent X} {Cprev : CenterSet X} {Wprev : Population Agent} {hold j : ℕ}
    (H : MIw P 2 k .incremental fc t st s0 Cprev Wprev hold j) :
    P.SatisfiesPF st.population st.centers 1 18 (Problem.proportionalThreshold st.population k) := by
  obtain ⟨hpj, hhold, _, hdvd⟩ := H.incr rfl
  have hh1 : 1 ≤ s0.h := by obtain ⟨gs, hgc⟩ := H.seg.gc; exact GC.h_pos_of_gc hgc
  rw [threshold_eq_cl]
  -- the current threshold dominates `h`
  have hT : s0.h ≤ cl k st.population.card := by
    rcases H.timing with ⟨_, _, _, h1, _⟩ | ⟨hlt, hj, h1, _⟩
    · rw [h1]; exact cl_mono (by omega)
    · rw [h1, hpj]; exact cl_dvd_lt hk (hdvd hlt) (by omega)
  have hpos : 1 ≤ st.population.card := by
    rcases H.timing with ⟨_, _, _, _, _, h2, _⟩ | ⟨hlt, hj, _⟩
    · omega
    · omega
  apply pf_of_bound P _ _ 1 18 (Lm 2) _ le_rfl (by norm_num) (by rw [Lm_two]; norm_num)
  · intro S _ hS
    have : (1 : ℝ) ≤ S.card := by
      have h2 : (1 : ℝ) ≤ (cl k st.population.card : ℝ) := by exact_mod_cast cl_pos hk hpos
      linarith
    exact Finset.card_pos.1 (by exact_mod_cast (show (0:ℝ) < S.card by linarith))
  · intro S hS hcard y hy r hr
    have hc : cl k st.population.card ≤ S.card := by exact_mod_cast (by linarith : ((cl k st.population.card : ℕ) : ℝ) ≤ S.card)
    have h1 : st.h ≤ S.card := by rw [H.inseg.h_eq]; omega
    exact midSeg_strong P (by norm_num) H.seg H.prev H.wprev H.hold_le H.inseg S
      (hS.trans H.pop_sub) h1 (by omega) y hy r hr

theorem pf_full (P : Problem Agent X) {k : ℕ} (hk : 0 < k) {fc t : ℕ}
    {st s0 : DynamicState Agent X} {Cprev : CenterSet X} {Wprev : Population Agent} {hold j : ℕ}
    (H : MIw P 2 k .fullyDynamic fc t st s0 Cprev Wprev hold j) (hne : st.population.Nonempty) :
    P.SatisfiesPF st.population st.centers
      (1 + 3 / (Problem.proportionalThreshold st.population k : ℝ)) 18
      (Problem.proportionalThreshold st.population k) := by
  rw [threshold_eq_cl]
  set T := cl k st.population.card with hTdef
  have hT1 : 1 ≤ T := cl_pos hk (Finset.card_pos.2 hne)
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT1
  have hg : (1 + 3 / (T : ℝ)) * T = T + 3 := by field_simp
  have hbd : s0.h ≤ T + 2 := by
    have hcl : ∀ m, m ≤ st.population.card + k → cl k m ≤ T + 1 := by
      intro m hm; rw [hTdef, ← cl_add hk]; exact cl_mono hm
    rcases H.timing with ⟨_, _, _, h1, h2, _⟩ | ⟨_, hj, h1, h2⟩
    · have := hcl s0.working.card (by omega); omega
    · have := Nat.mod_lt (t - fc - 1) hk
      have := hcl s0.working.card (by omega); omega
  have hold' := H.hold_le
  have hg1 : (1 : ℝ) ≤ 1 + 3 / (T : ℝ) := by
    have : (0:ℝ) ≤ 3 / (T:ℝ) := by positivity
    linarith
  apply pf_of_bound P _ _ _ 18 (Lm 2) _ hg1 (by norm_num) (by rw [Lm_two]; norm_num)
  · intro S _ hS
    rw [hg] at hS
    exact Finset.card_pos.1 (by exact_mod_cast (show (0:ℝ) < S.card by linarith))
  · intro S hS hcard y hy r hr
    rw [hg] at hcard
    have hc : T + 3 ≤ S.card := by exact_mod_cast (by push_cast; linarith : ((T + 3 : ℕ) : ℝ) ≤ S.card)
    have h1 : st.h ≤ S.card := by rw [H.inseg.h_eq]; omega
    exact midSeg_strong P (by norm_num) H.seg H.prev H.wprev H.hold_le H.inseg S
      (hS.trans H.pop_sub) h1 (by omega) y hy r hr

end Dyn

end DynamicPFClustering


-- ===== Solutions/DPF/Exist.lean =====



noncomputable section
namespace DynamicPFClustering

namespace Dyn

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-! ### Existence of each step -/

theorem vgu_exists (P : Problem Agent X) (β : ℝ) (k : ℕ) (s : DynamicState Agent X) (a : Agent)
    (pop' : Population Agent) (hins : IsInsertion s.population pop' a) (hC : s.centers.card = k)
    {g0 : GroupFamily Agent} {m : ℕ} {c : Prop} {j : ℕ}
    (G : GF g0 m s.groups s.working s.h c j) (hc : c → s.h ≤ (insert a s.working).card)
    (hcnt : ∀ g', GF g0 m g' (insert a s.working) s.h c (j + 1) → g'.card ≤ k)
    (hempty : ∅ ∈ s.groups → s.serve ∅ = P.ballCenter ∅) :
    ∃ s', ValidGroupUpdate P β k a s s' := by
  set W' := insert a s.working with hW'
  set B := P.localBall W' s.h a with hB
  set ov := s.groups.filter (fun G => ¬ Disjoint G B) with hov
  have hBW : B ⊆ W' := P.localBall_subset _ _ _
  have haW : a ∈ W' := Finset.mem_insert_self _ _
  have hWW : s.working ⊆ W' := Finset.subset_insert _ _
  have hWc : W'.card ≤ s.working.card + 1 := Finset.card_insert_le _ _
  have hBc : c → s.h ≤ B.card := fun h' => P.localBall_card _ _ _ haW (hc h')
  have hself : ∀ G ∈ s.groups, Disjoint G B → G = B → s.serve B = P.ballCenter B := by
    intro G0 hG0 hd he
    rw [he] at hd hG0
    have h0 : B = ∅ := Finset.disjoint_self_iff_empty _ |>.1 hd
    rw [h0] at hG0 ⊢
    exact hempty hG0
  have hupd : ∀ G ∈ s.groups, Disjoint G B →
      Function.update s.serve B (P.ballCenter B) G = s.serve G := by
    intro G hG hd
    by_cases he : G = B
    · rw [he, Function.update_self]; exact (hself G hG hd he).symm
    · exact Function.update_of_ne he _ _
  by_cases hov0 : ov = ∅
  · have hdis : ∀ G ∈ s.groups, Disjoint G B := by
      intro G hG
      by_contra hd
      have : G ∈ ov := Finset.mem_filter.2 ⟨hG, hd⟩
      rw [hov0] at this; simp at this
    have Gg : GF g0 m (insert B s.groups) W' s.h c (j + 1) := by
      refine gf_ins G _ le_rfl ?_ hBW hWW hWc hBc
      intro H hH hne
      exact hdis H ((Finset.mem_insert.1 hH).resolve_left hne)
    set sv := Function.update s.serve B (P.ballCenter B)
    have hcard : (servingCenters sv (insert B s.groups)).card ≤ k :=
      Finset.card_image_le.trans (hcnt _ Gg)
    obtain ⟨C', hC'⟩ := oad_exists s.centers (P.ballCenter B) _ k hC hcard
    refine ⟨⟨pop', W', s.deleted, insert B s.groups, s.resetGroups, C', sv, s.h, s.hOld⟩,
      hins, rfl, rfl, rfl, rfl, rfl, ?_⟩
    left
    exact ⟨hov0, rfl, Function.update_self _ _ _, fun G hG => hupd G hG (hdis G hG), hC'⟩
  · have hovne : ov.Nonempty := Finset.nonempty_iff_ne_empty.2 hov0
    obtain ⟨Gs, hGs, hmin⟩ := Finset.exists_min_image ov (fun G => P.ballRadius G) hovne
    by_cases hlt : β * P.localRadius W' s.h a < P.ballRadius Gs
    · have hdis : ∀ G ∈ s.groups \ ov, Disjoint G B := by
        intro G hG
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hG
        by_contra hd
        exact h2 (Finset.mem_filter.2 ⟨h1, hd⟩)
      have Gg : GF g0 m (insert B (s.groups \ ov)) W' s.h c (j + 1) := by
        refine gf_ins G _ (Finset.insert_subset_insert _ Finset.sdiff_subset) ?_ hBW hWW hWc hBc
        intro H hH hne
        exact hdis H ((Finset.mem_insert.1 hH).resolve_left hne)
      set sv := Function.update s.serve B (P.ballCenter B)
      have hcard : (servingCenters sv (insert B (s.groups \ ov))).card ≤ k :=
        Finset.card_image_le.trans (hcnt _ Gg)
      obtain ⟨C', hC'⟩ := oad_exists s.centers (P.ballCenter B) _ k hC hcard
      refine ⟨⟨pop', W', s.deleted, insert B (s.groups \ ov), s.resetGroups, C', sv, s.h, s.hOld⟩,
        hins, rfl, rfl, rfl, rfl, rfl, ?_⟩
      right
      refine ⟨hovne, Gs, hGs, hmin, Or.inl ⟨hlt, rfl, Function.update_self _ _ _, ?_, hC'⟩⟩
      intro G hG
      exact hupd G (Finset.mem_sdiff.1 hG).1 (hdis G hG)
    · have Gg : GF g0 m s.groups W' s.h c (j + 1) :=
        ⟨G.disj, fun G1 h1 => (G.gsub G1 h1).trans hWW, G.big,
          by have := G.gcount; omega, by have := G.wcount; omega⟩
      set sv := Function.update s.serve Gs (P.ballCenter Gs)
      have hcard : (servingCenters sv s.groups).card ≤ k :=
        Finset.card_image_le.trans (hcnt _ Gg)
      obtain ⟨C', hC'⟩ := oad_exists s.centers (P.ballCenter Gs) _ k hC hcard
      refine ⟨⟨pop', W', s.deleted, s.groups, s.resetGroups, C', sv, s.h, s.hOld⟩,
        hins, rfl, rfl, rfl, rfl, rfl, ?_⟩
      right
      refine ⟨hovne, Gs, hGs, hmin, Or.inr ⟨le_of_not_gt hlt, rfl, Function.update_self _ _ _,
        ?_, hC'⟩⟩
      intro G _ hne
      exact Function.update_of_ne hne _ _

theorem bd_exists (s : DynamicState Agent X) (d : Agent) (pop' : Population Agent)
    (hdel : IsDeletion s.population pop' d) : ∃ s', BufferedDeletion d s s' :=
  ⟨⟨pop', s.working, insert d s.deleted, s.groups, s.resetGroups, s.centers, s.serve, s.h,
    s.hOld⟩, hdel, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem gr_exists (P : Problem Agent X) {k : ℕ} (s : DynamicState Agent X)
    (hC : s.centers.card = k) (hg : s.groups.card ≤ k) : ∃ s', GradualReplacement P s s' := by
  by_cases he : s.resetGroups ∩ s.groups = ∅
  · exact ⟨s, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨he, rfl⟩⟩
  · obtain ⟨G, hG⟩ := Finset.nonempty_iff_ne_empty.2 he
    set sv := Function.update s.serve G (P.ballCenter G)
    have hcard : (servingCenters sv s.groups).card ≤ k := Finset.card_image_le.trans hg
    obtain ⟨C', hC'⟩ := oad_exists s.centers (P.ballCenter G) _ k hC hcard
    refine ⟨⟨s.population, s.working, s.deleted, s.groups, s.resetGroups.erase G, C', sv, s.h,
      s.hOld⟩, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨G, hG, rfl, Function.update_self _ _ _,
      fun H _ hne => Function.update_of_ne hne _ _, hC'⟩⟩

theorem reset_exists (P : Problem Agent X) {k : ℕ} (hk : 0 < k) (s : DynamicState Agent X)
    (hC : s.centers.Nonempty) :
    ∃ s', CycleReset P k s s' := by
  have hh : 1 ≤ (s.population.card + k + k - 1) / k := by
    rw [Nat.le_div_iff_mul_le hk]; omega
  obtain ⟨gs, sv, hgc⟩ := GC.exists_gc P s.population _ hh
  have hnear : ∀ G : Group Agent, ∃ c, IsNearestSelectedCenter P s.centers G c := by
    intro G
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image s.centers
      (fun c => dist c (P.ballCenter G)) hC
    exact ⟨c, hc, hmin⟩
  choose nr hnr using hnear
  exact ⟨⟨s.population, s.population, ∅, gs, gs, s.centers, nr, _, s.h⟩, rfl, rfl, rfl, rfl,
    rfl, rfl, sv, hgc, rfl, fun G _ => hnr G⟩

/-- Extending a set of at most `k` feasible centers to exactly `k`. -/
theorem extend_centers (P : Problem Agent X) {k : ℕ} (A : CenterSet X)
    (hA : ∀ c ∈ A, c ∈ P.feasible) (hAk : A.card ≤ k) (henough : ∃ C : CenterSet X,
      P.IsCenterSolution C k) : ∃ C', A ⊆ C' ∧ P.IsCenterSolution C' k := by
  obtain ⟨C, hCf, hCk⟩ := henough
  have h1 : k - A.card ≤ (C \ A).card := by
    have := Finset.le_card_sdiff A C
    omega
  obtain ⟨D, hD, hDc⟩ := Finset.exists_subset_card_eq h1
  have hdis : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro x hx hxD
    exact (Finset.mem_sdiff.1 (hD hxD)).2 hx
  refine ⟨A ∪ D, Finset.subset_union_left, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_union.1 hc with h | h
    · exact hA c h
    · exact hCf c (Finset.mem_sdiff.1 (hD h)).1
  · rw [Finset.card_union_of_disjoint hdis]; omega

/-- Dependent choice along rounds. -/
theorem dep_seq {α ρ : Type*} [Nonempty ρ] (bef aft : ρ → α) (Good : ℕ → α → Prop)
    (Step : ℕ → ρ → Prop) (s : α) (h0 : Good 0 s)
    (hs : ∀ t a, Good t a → ∃ r, bef r = a ∧ Step t r ∧ Good (t + 1) (aft r)) :
    ∃ f : ℕ → ρ, bef (f 0) = s ∧ (∀ t, Good t (bef (f t))) ∧
      ∀ t, Step t (f t) ∧ bef (f (t + 1)) = aft (f t) := by
  have : ∀ t a, ∃ r, Good t a → (bef r = a ∧ Step t r ∧ Good (t + 1) (aft r)) := by
    intro t a
    by_cases h : Good t a
    · obtain ⟨r, hr⟩ := hs t a h
      exact ⟨r, fun _ => hr⟩
    · exact ⟨Classical.arbitrary ρ, fun h' => absurd h' h⟩
  choose nx hnx using this
  let g : ℕ → α := fun n => Nat.rec s (fun n a => aft (nx n a)) n
  have hg : ∀ n, Good n (g n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hnx n (g n) ih).2.2
  exact ⟨fun n => nx n (g n), (hnx 0 s h0).1, fun t => (hnx t _ (hg t)).1 ▸ hg t,
    fun t => ⟨(hnx t _ (hg t)).2.1, (hnx (t + 1) _ (hg (t + 1))).1⟩⟩

/-! ### Existence of a round -/

theorem empty_serve {P : Problem Agent X} {β : ℝ} {s0 s : DynamicState Agent X} {C : CenterSet X}
    (Hs : SegStart P s0 C) (I : InSeg P β s0 s) :
    ∅ ∈ s.groups → s.serve ∅ = P.ballCenter ∅ := by
  intro h
  rcases I.iF ∅ h with e | ⟨_, h0, _⟩
  · exact e
  · exfalso
    obtain ⟨gs, hgc⟩ := Hs.gc
    have := (GC.output_props hgc).2.1 ∅ h0
    have := GC.h_pos_of_gc hgc
    simp at *; omega

theorem upd_gr_ins (P : Problem Agent X) (β : ℝ) {k : ℕ} (R : DynamicState Agent X)
    (hC : P.IsCenterSolution R.centers k)
    {g0 : GroupFamily Agent} {m : ℕ} {c : Prop} {j : ℕ}
    (G : GF g0 m R.groups R.working R.h c j) (hc : ∀ a, c → R.h ≤ (insert a R.working).card)
    (hcnt : ∀ g' W', GF g0 m g' W' R.h c (j + 1) → g'.card ≤ k)
    (hempty : ∅ ∈ R.groups → R.serve ∅ = P.ballCenter ∅)
    (a : Agent) (pop' : Population Agent) (hins : IsInsertion R.population pop' a) :
    ∃ U A, ValidGroupUpdate P β k a R U ∧ GradualReplacement P U A ∧ A.population = pop' := by
  obtain ⟨U, hV⟩ := vgu_exists P β k R a pop' hins hC.2 G (hc a) (fun g' => hcnt g' _) hempty
  have St := vgu_instep (k := k) P hV
  obtain ⟨⟨_, hp⟩, hw, _, hh, _⟩ := vgu_unfold hV
  have GU := gf_vgu P hV G (by rw [hw]; exact hc a)
  rw [hh] at GU
  obtain ⟨A, hA⟩ := gr_exists P U (St.centers hC).2 (hcnt _ _ GU)
  refine ⟨U, A, hV, hA, ?_⟩
  rw [hA.1, hp, hins.2]

theorem upd_gr_del (P : Problem Agent X) (β : ℝ) {k : ℕ} (R : DynamicState Agent X)
    (hC : P.IsCenterSolution R.centers k)
    {g0 : GroupFamily Agent} {m : ℕ} {c : Prop} {j : ℕ}
    (G : GF g0 m R.groups R.working R.h c j)
    (hcnt : ∀ g' W', GF g0 m g' W' R.h c (j + 1) → g'.card ≤ k)
    (d : Agent) (pop' : Population Agent) (hdel : IsDeletion R.population pop' d) :
    ∃ U A, BufferedDeletion d R U ∧ GradualReplacement P U A ∧ A.population = pop' := by
  obtain ⟨U, hD⟩ := bd_exists R d pop' hdel
  have St := bd_instep (β := β) (k := k) P hD
  have hD' := hD
  obtain ⟨⟨_, hp⟩, _, _, hg, _⟩ := hD'
  have hcard : U.groups.card ≤ k := by rw [hg]; exact hcnt _ _ (gf_same G (by omega))
  obtain ⟨A, hA⟩ := gr_exists P U (St.centers hC).2 hcard
  refine ⟨U, A, hD, hA, ?_⟩
  rw [hA.1, hp, hdel.2]

theorem round_exists (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} (hk : 0 < k)
    {mode : DynamicMode} {fc t : ℕ}
    {st s0 : DynamicState Agent X} {Cprev : CenterSet X} {Wprev : Population Agent} {hold j : ℕ}
    (H : MIw P β k mode fc t st s0 Cprev Wprev hold j)
    (hfull : mode = .fullyDynamic → fc = 0) (pop' : Population Agent)
    (hupd : (∃ a, IsInsertion st.population pop' a) ∨
      (mode = .fullyDynamic ∧ ∃ d, IsDeletion st.population pop' d)) :
    ∃ r : DynamicRound Agent X, r.before = st ∧ RoundOK P β k fc t r ∧
      (mode = .incremental → r.updateKind = .insertion) ∧ r.after.population = pop' := by
  have hh1 : 1 ≤ s0.h := by obtain ⟨gs, hgc⟩ := H.seg.gc; exact GC.h_pos_of_gc hgc
  have hsh : st.h = s0.h := H.inseg.h_eq
  by_cases ht : t < fc
  · -- prefix round: an insertion
    obtain ⟨a, hins⟩ : ∃ a, IsInsertion st.population pop' a := by
      rcases hupd with h | ⟨hm, _⟩
      · exact h
      · have := hfull hm; omega
    rcases H.timing with ⟨_, hj, _, _, _, _, hmk⟩ | ⟨hlt, _⟩
    swap; · omega
    have hcnt : ∀ g' W', GF s0.groups s0.working.card g' W' st.h (t ≤ fc ∨ s0.groups.Nonempty)
        (j + 1) → g'.card ≤ k := by
      intro g' W' G'
      exact count_le G' (fun _ => ⟨by omega, by rw [hsh]; omega⟩) (fun hc => absurd (Or.inl (by omega)) hc)
    obtain ⟨U, hV⟩ := vgu_exists P β k st a pop' hins H.centers.2 H.gf
      (hc_of H (Finset.subset_insert _ _)) (fun g' => hcnt g' _) (empty_serve H.seg H.inseg)
    refine ⟨⟨st, st, U, U, .insertion, a⟩, rfl, ?_, fun _ => rfl, ?_⟩
    · unfold RoundOK; rw [if_pos ht]; exact ⟨rfl, rfl, hV, rfl⟩
    · obtain ⟨⟨_, hp⟩, _⟩ := vgu_unfold hV
      show U.population = pop'
      rw [hp, hins.2]
  · have hfc : fc ≤ t := by omega
    by_cases hmod : (t - fc) % k = 0
    · -- reset round
      obtain ⟨R, hCR⟩ := reset_exists P hk st (Finset.card_pos.1 (by rw [H.centers.2]; exact hk))
      obtain ⟨hpop, hwork, _, _, hh, hcent, gs, hgc, hrg, _⟩ := hCR
      obtain ⟨hsubG, hcardG, hdisG, _⟩ := GC.output_props hgc
      have hRh : R.h = cl k st.population.card + 1 := hh.trans (reset_h hk _)
      have hRw : R.working.card = st.population.card := by rw [hwork]
      have hC : P.IsCenterSolution R.centers k := by rw [hcent]; exact H.centers
      have G0 : GF R.groups R.working.card R.groups R.working R.h R.groups.Nonempty 0 :=
        ⟨hdisG, hsubG, fun _ => hcardG, by omega, by omega⟩
      have hcnt : ∀ g' W', GF R.groups R.working.card g' W' R.h R.groups.Nonempty (0 + 1) →
          g'.card ≤ k := by
        intro g' W' G'
        have := le_mul_cl hk st.population.card
        refine count_le G' (fun _ => ⟨by omega, ?_⟩) (fun hc => ⟨?_, by omega⟩)
        · rw [hRw, hRh, Nat.mul_add]; omega
        · exact Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hc)
      have hc : ∀ a, R.groups.Nonempty → R.h ≤ (insert a R.working).card := by
        rintro a ⟨G, hG⟩
        exact (hcardG G hG).trans ((Finset.card_le_card (hsubG G hG)).trans
          (Finset.card_le_card (Finset.subset_insert _ _)))
      have hempty : ∅ ∈ R.groups → R.serve ∅ = P.ballCenter ∅ := by
        intro h0
        have := hcardG ∅ h0
        simp at this; omega
      have hRpop : R.population = st.population := hpop
      rcases hupd with ⟨a, hins⟩ | ⟨hmf, d, hdel⟩
      · rw [← hRpop] at hins
        obtain ⟨U, A, hV, hG, hA⟩ := upd_gr_ins P β R hC G0 hc hcnt hempty a pop' hins
        refine ⟨⟨st, R, U, A, .insertion, a⟩, rfl, ?_, fun _ => rfl, hA⟩
        unfold RoundOK; rw [if_neg ht]
        exact ⟨Or.inl ⟨hmod, ⟨hpop, hwork, ‹_›, ‹_›, hh, hcent, gs, hgc, hrg, ‹_›⟩⟩,
          Or.inl ⟨rfl, hV⟩, hG⟩
      · rw [← hRpop] at hdel
        obtain ⟨U, A, hD, hG, hA⟩ := upd_gr_del P β R hC G0 hcnt d pop' hdel
        refine ⟨⟨st, R, U, A, .deletion, d⟩, rfl, ?_, ?_, hA⟩
        · unfold RoundOK; rw [if_neg ht]
          exact ⟨Or.inl ⟨hmod, ⟨hpop, hwork, ‹_›, ‹_›, hh, hcent, gs, hgc, hrg, ‹_›⟩⟩,
            Or.inr ⟨rfl, hD⟩, hG⟩
        · intro hm; rw [hm] at hmf; exact absurd hmf (by simp)
    · -- regular round
      rcases H.timing with ⟨hle, _⟩ | ⟨hlt, hj, hh0, _⟩
      · exfalso; apply hmod; rw [show t - fc = 0 by omega, Nat.zero_mod]
      have hmc := mod_succ_cases hk (t - fc - 1)
      rw [show t - fc - 1 + 1 = t - fc by omega] at hmc
      rcases hmc with ⟨h0, _⟩ | ⟨hstep, hlt2⟩
      · exact absurd h0 hmod
      have hcnt : ∀ g' W', GF s0.groups s0.working.card g' W' st.h
          (t ≤ fc ∨ s0.groups.Nonempty) (j + 1) → g'.card ≤ k := by
        intro g' W' G'
        have := le_mul_cl hk s0.working.card
        refine count_le G' (fun _ => ⟨by omega, ?_⟩) (fun hc => ⟨?_, by omega⟩)
        · rw [hsh, hh0, Nat.mul_add]; omega
        · have : ¬ s0.groups.Nonempty := fun h => hc (Or.inr h)
          exact Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 this)
      have hc : ∀ a, (t ≤ fc ∨ s0.groups.Nonempty) → st.h ≤ (insert a st.working).card :=
        fun a => hc_of H (Finset.subset_insert _ _)
      rcases hupd with ⟨a, hins⟩ | ⟨hmf, d, hdel⟩
      · obtain ⟨U, A, hV, hG, hA⟩ := upd_gr_ins P β st H.centers H.gf hc hcnt
          (empty_serve H.seg H.inseg) a pop' hins
        refine ⟨⟨st, st, U, A, .insertion, a⟩, rfl, ?_, fun _ => rfl, hA⟩
        unfold RoundOK; rw [if_neg ht]
        exact ⟨Or.inr ⟨hmod, rfl⟩, Or.inl ⟨rfl, hV⟩, hG⟩
      · obtain ⟨U, A, hD, hG, hA⟩ := upd_gr_del P β st H.centers H.gf hcnt d pop' hdel
        refine ⟨⟨st, st, U, A, .deletion, d⟩, rfl, ?_, ?_, hA⟩
        · unfold RoundOK; rw [if_neg ht]
          exact ⟨Or.inr ⟨hmod, rfl⟩, Or.inr ⟨rfl, hD⟩, hG⟩
        · intro hm; rw [hm] at hmf; exact absurd hmf (by simp)

end Dyn

end DynamicPFClustering


-- ===== /tmp/x/final_lib.lean =====



noncomputable section
namespace DynamicPFClustering

namespace Dyn

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

theorem exists_exec (P : Problem Agent X) (k : ℕ) (N0 : Population Agent)
    (hk : 0 < k) (hN0 : N0.Nonempty)
    (henough : ∃ C : CenterSet X, P.IsCenterSolution C k) (mode : DynamicMode)
    (Nseq : ℕ → Population Agent) (h0 : Nseq 0 = N0)
    (hstream : ∀ t, (∃ a, IsInsertion (Nseq t) (Nseq (t + 1)) a) ∨
      (mode = .fullyDynamic ∧ ∃ d, IsDeletion (Nseq t) (Nseq (t + 1)) d)) :
    ∃ E : DynamicExecution P mode k, E.beta = 2 ∧ ∀ t, (E.round t).before.population = Nseq t := by
  have hm1 : 1 ≤ N0.card := Finset.card_pos.2 hN0
  set h0' := cl k N0.card with hh0'
  have hh : 1 ≤ h0' := cl_pos hk hm1
  obtain ⟨gs, gsv, hgc⟩ := GC.exists_gc P N0 h0' hh
  obtain ⟨hsubG, hcardG, hdisG, _⟩ := GC.output_props hgc
  have hgk : gs.card ≤ k := by
    have h1 := family_card_mul_le gs N0 h0' hdisG hsubG hcardG
    have h2 := le_mul_cl hk N0.card
    have h3 : gs.card * h0' ≤ k * h0' := by rw [hh0'] at h1 ⊢; omega
    exact Nat.le_of_mul_le_mul_right h3 hh
  obtain ⟨C, hAC, hC⟩ := extend_centers P (servingCenters (fun G => P.ballCenter G) gs)
    (by
      intro c hc
      obtain ⟨G, _, rfl⟩ := Finset.mem_image.1 hc
      exact P.ballCenter_feasible G)
    (Finset.card_image_le.trans hgk) henough
  let s : DynamicState Agent X := ⟨N0, N0, ∅, gs, gs, C, fun G => P.ballCenter G, h0', h0'⟩
  have init : IsDynamicInitialization P k s :=
    ⟨rfl, rfl, rfl, rfl, gsv, hgc, rfl, fun _ _ => rfl, hAC, hC⟩
  let fc : ℕ := if mode = .incremental then k * h0' - N0.card else 0
  have hfc1 : mode = .incremental → fc = k * s.h - s.population.card := by
    intro hm; simp only [fc, if_pos hm]; rfl
  have hfc2 : mode = .fullyDynamic → fc = 0 := by
    intro hm; simp only [fc]; rw [if_neg (by rw [hm]; simp)]
  have hβ : (1 : ℝ) < 2 := by norm_num
  obtain ⟨a0, _⟩ := hN0
  haveI : Nonempty (DynamicRound Agent X) := ⟨⟨s, s, s, s, .insertion, a0⟩⟩
  obtain ⟨f, hf0, hgood, hf⟩ := dep_seq (fun r : DynamicRound Agent X => r.before)
    (fun r => r.after)
    (fun t st => MI P 2 k mode fc t st ∧ st.population = Nseq t)
    (fun t r => RoundOK P 2 k fc t r ∧ (mode = .incremental → r.updateKind = .insertion)) s
    ⟨mi_init P hβ hk init ⟨a0, ‹_›⟩ hfc1 hfc2, h0.symm⟩
    (by
      rintro t st ⟨⟨s0, Cp, Wp, ho, j, H⟩, hpop⟩
      have hupd := hstream t
      rw [← hpop] at hupd
      obtain ⟨r, hrb, hok, hins, hpa⟩ := round_exists P hβ hk H hfc2 _ hupd
      refine ⟨r, hrb, ⟨hok, hins⟩, ?_, hpa⟩
      rw [← hrb] at H
      exact mi_step P hβ hk ⟨_, _, _, _, _, H⟩ hok hins)
  let E : DynamicExecution P mode k :=
    { beta := 2
      firstCycle := fc
      round := f
      k_pos := hk
      beta_ge_one := by norm_num
      initial := by rw [hf0]; exact init
      prefix_length := fun hm => by rw [hf0]; exact hfc1 hm
      fully_starts_immediately := hfc2
      valid := fun t => (hf t).1.1
      mode_updates := fun t => (hf t).1.2
      continuous := fun t => (hf t).2 }
  exact ⟨E, rfl, fun t => (hgood t).2⟩

end Dyn

end DynamicPFClustering



open DynamicPFClustering in
theorem solution {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (k : ℕ) (N0 : Population Agent)
    (hk : 0 < k) (hN0 : N0.Nonempty)
    (henough : ∃ C : CenterSet X, P.IsCenterSolution C k) :
    (∀ Nseq : ℕ → Population Agent, Nseq 0 = N0 → IsIncrementalStream Nseq →
      ∃ inc : DynamicExecution P .incremental k,
        inc.beta = 2 ∧ ∀ t, (inc.round t).before.population = Nseq t) ∧
    (∀ inc : DynamicExecution P .incremental k,
      inc.beta = 2 → (inc.round 0).before.population = N0 →
        (P.IsCenterSolution (inc.round 0).before.centers k ∧
          P.SatisfiesPF (inc.round 0).before.population (inc.round 0).before.centers
            1 18 (Problem.proportionalThreshold (inc.round 0).before.population k)) ∧
        ∀ t,
          P.IsCenterSolution (inc.round t).after.centers k ∧
          RecourseAtMost 2 (inc.round t).before.centers (inc.round t).after.centers ∧
          P.SatisfiesPF (inc.round t).after.population (inc.round t).after.centers
            1 18 (Problem.proportionalThreshold (inc.round t).after.population k)) ∧
    (∀ Nseq : ℕ → Population Agent, Nseq 0 = N0 → IsFullyDynamicStream Nseq →
      ∃ full : DynamicExecution P .fullyDynamic k,
        full.beta = 2 ∧ ∀ t, (full.round t).before.population = Nseq t) ∧
    (∀ full : DynamicExecution P .fullyDynamic k,
      full.beta = 2 → (full.round 0).before.population = N0 →
        (P.IsCenterSolution (full.round 0).before.centers k ∧
          P.SatisfiesPF (full.round 0).before.population (full.round 0).before.centers
            (1 + 3 / (Problem.proportionalThreshold (full.round 0).before.population k : ℝ)) 18
            (Problem.proportionalThreshold (full.round 0).before.population k)) ∧
        ∀ t,
          P.IsCenterSolution (full.round t).after.centers k ∧
          RecourseAtMost 2 (full.round t).before.centers (full.round t).after.centers ∧
          ((full.round t).after.population.Nonempty →
            P.SatisfiesPF (full.round t).after.population (full.round t).after.centers
              (1 + 3 / (Problem.proportionalThreshold (full.round t).after.population k : ℝ)) 18
              (Problem.proportionalThreshold (full.round t).after.population k))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Nseq h0 hs
    exact Dyn.exists_exec P k N0 hk hN0 henough .incremental Nseq h0 (fun t => Or.inl (hs t))
  · intro inc hb hpop
    have hβ : 1 < inc.beta := by rw [hb]; norm_num
    have HM := Dyn.exec_MI inc hβ (by rw [hpop]; exact hN0)
    have HC := Dyn.exec_centers inc
    refine ⟨⟨(HC 0).1, ?_⟩, fun t => ⟨(HC t).2.1, (HC t).2.2, ?_⟩⟩
    · obtain ⟨_, _, _, _, _, H⟩ := HM 0
      rw [hb] at H
      exact Dyn.pf_incr P hk H
    · obtain ⟨_, _, _, _, _, H⟩ := HM (t + 1)
      rw [hb, inc.continuous t] at H
      exact Dyn.pf_incr P hk H
  · intro Nseq h0 hs
    exact Dyn.exists_exec P k N0 hk hN0 henough .fullyDynamic Nseq h0
      (fun t => (hs t).imp id (fun h => ⟨rfl, h⟩))
  · intro full hb hpop
    have hβ : 1 < full.beta := by rw [hb]; norm_num
    have HM := Dyn.exec_MI full hβ (by rw [hpop]; exact hN0)
    have HC := Dyn.exec_centers full
    refine ⟨⟨(HC 0).1, ?_⟩, fun t => ⟨(HC t).2.1, (HC t).2.2, fun hne => ?_⟩⟩
    · obtain ⟨_, _, _, _, _, H⟩ := HM 0
      rw [hb] at H
      exact Dyn.pf_full P hk H (by rw [hpop]; exact hN0)
    · obtain ⟨_, _, _, _, _, H⟩ := HM (t + 1)
      rw [hb, full.continuous t] at H
      exact Dyn.pf_full P hk H hne
