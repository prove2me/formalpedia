-- Prove2me | solution 1 for SellSuppInfo.error_event_supplement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:34.661731+00:00
-- url     : https://prove2.me/submissions/d81f44db-8157-4a04-b517-fbea8dd9042f

import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType
import Theorems.hex_42.hex_bb.Thm_SellSuppInfo_unitInterval_section_split

open MeasureTheory SellSuppInfo Set Filter Topology
variable {Ω A : Type*} [Fintype Ω] [Fintype A]

private theorem cond_sdiff (s e : Set (Ω × unitInterval)) (h : e ⊆ s)
    (he : SectionsMeasurable e) (ω : Ω) :
    condProb (s \ e) ω = condProb s ω - condProb e ω :=
  measureReal_sdiff (show sec e ω ⊆ sec s ω from fun _ hx => h hx) (he ω)

private theorem payoff_sdiff (D : DecisionProblem Ω A) (s e : Set (Ω × unitInterval))
    (h : e ⊆ s) (he : SectionsMeasurable e) (b : A) :
    payoffAt D (s \ e) b = payoffAt D s b - payoffAt D e b := by
  simp only [payoffAt,cond_sdiff s e h he,mul_sub,sub_mul,Finset.sum_sub_distrib]

private theorem msg_eq (D : DecisionProblem Ω A) (s : Set (Ω × unitInterval)) (b : A)
    (hb : ∀ c, payoffAt D s c ≤ payoffAt D s b) : msgValue D s = payoffAt D s b := by
  haveI : Nonempty A := ⟨b⟩
  exact le_antisymm (ciSup_le hb) (le_ciSup (Set.finite_range _).bddAbove b)

private theorem two_cell (D : DecisionProblem Ω A) [Nonempty A] (e : Set (Ω × unitInterval))
    (he : SectionsMeasurable e) (hne : e.Nonempty) (hnc : eᶜ.Nonempty) :
    ∃ σ : Signal Ω, ∀ (π : Signal Ω), ∀ s ∈ π.msgs, e ⊆ s →
      V D σ π = msgValue D e + msgValue D (s \ e) - msgValue D s := by
  classical
  have hne' : e ≠ eᶜ := fun h => by
    obtain ⟨x,hx⟩ := hne
    exact (show x ∈ eᶜ from h ▸ hx) hx
  let σ : Signal Ω := ⟨{e,eᶜ},by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact ⟨hne,he⟩
      · exact ⟨hnc,fun ω => (he ω).compl⟩
    · intro p hp q hq hn
      simp only [Finset.coe_insert,Finset.coe_singleton,mem_insert_iff,mem_singleton_iff] at hp hq
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
      · exact (hn rfl).elim
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact (hn rfl).elim
    · simp⟩
  refine ⟨σ,?_⟩
  intro π s hs hes
  have hempty : msgValue D ∅ = 0 := by simp [msgValue,payoffAt,condProb,sec]
  unfold V Ujoin U
  rw [Finset.sum_comm,← Finset.sum_sub_distrib,Finset.sum_eq_single s]
  · simp only [σ,Finset.sum_insert (Finset.notMem_singleton.mpr hne'),Finset.sum_singleton]
    rw [inter_eq_left.mpr hes,show eᶜ ∩ s = s \ e by ext x; exact and_comm]
  · intro p hp hps
    have dis : Disjoint e p := (π.isPartition.2.1 hs hp hps.symm).mono_left hes
    simp only [σ,Finset.sum_insert (Finset.notMem_singleton.mpr hne'),Finset.sum_singleton,
      dis.inter_eq,hempty,zero_add]
    rw [inter_eq_right.mpr (show p ⊆ eᶜ from fun x hx he => Set.disjoint_left.mp dis he hx),sub_self]
  · simp [hs]

theorem solution (D : DecisionProblem Ω A) (πL πH : Signal Ω) (a : Set (Ω × unitInterval) → A)
    (ha : IsInterimSelection D a) (ω : Ω) (sL : Set (Ω × unitInterval)) (hsL : sL ∈ πL.msgs) (sH : Set (Ω × unitInterval)) (hsH : sH ∈ πH.msgs)
    (hp : 0 < condProb (sL ∩ sH) ω) (hw : a sL ≠ D.aStar ω)
    (hr : ∀ b : A, b ≠ D.aStar ω → payoffAt D sH b < payoffAt D sH (D.aStar ω)) :
    ∃ σ : Signal Ω, 0 < V D σ πL ∧ V D σ πH = 0 := by
  classical
  let b := D.aStar ω
  haveI : Nonempty A := ⟨b⟩
  let F := fun (c : A) (δ : ℝ) => payoffAt D sH c - D.μ0 ω * δ * D.u c ω
  have stab (c : A) : ∀ᶠ δ in 𝓝 (0 : ℝ), F c δ ≤ F b δ := by
    by_cases hc : c = b
    · simp [hc]
    · have cont (d : A) : ContinuousAt (F d) 0 := by dsimp [F]; fun_prop
      exact ((cont c).eventually_lt (cont b) (by simpa [F,b] using hr c hc)).mono fun _ h => h.le
  have st : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c, F c δ ≤ F b δ :=
    ((Filter.eventually_all.mpr stab).filter_mono nhdsWithin_le_nhds)
  have nearby : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < condProb (sL ∩ sH) ω ∧ ∀ c, F c δ ≤ F b δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),st] with δ h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨δ,hδ,hδ',hopt⟩ := nearby.exists
  let S := sec (sL ∩ sH) ω
  have hS : MeasurableSet S := ((πL.isPartition.1 sL ‹_›).2 ω).inter ((πH.isPartition.1 sH ‹_›).2 ω)
  obtain ⟨t,ht,htm,htδ⟩ := unitInterval_section_split S hS δ hδ.le hδ'.le
  let e := {p : Ω × unitInterval | p.1 = ω ∧ p.2 ∈ t}
  have hesec (w) : sec e w = if w = ω then t else ∅ := by
    ext x; by_cases h : w = ω <;> simp [e,sec,h]
  have he : SectionsMeasurable e := by intro w; rw [hesec]; split <;> simp [htm]
  have hepos : t.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at htδ
    simp at htδ; linarith
  have hncomp : tᶜ.Nonempty := by
    by_contra hn
    have hu : t = univ := Set.eq_univ_of_forall fun x => by by_contra hx; exact hn ⟨x,hx⟩
    have hle : volume.real S ≤ volume.real t := measureReal_mono (hu ▸ subset_univ _)
    change δ < volume.real S at hδ'
    linarith
  obtain ⟨σ,hσ⟩ := two_cell D e he
    (by obtain ⟨x,hx⟩ := hepos; exact ⟨(ω,x),rfl,hx⟩)
    (by obtain ⟨x,hx⟩ := hncomp; exact ⟨(ω,x),fun h => hx h.2⟩)
  have heSub : e ⊆ sL ∩ sH := by
    rintro ⟨w,x⟩ ⟨hw,hx⟩
    change w = ω at hw; subst w; exact ht hx
  have pay (c : A) : payoffAt D e c = D.μ0 ω * δ * D.u c ω := by
    unfold payoffAt
    rw [Finset.sum_eq_single ω]
    · simp [condProb,hesec,← htδ,Measure.real]
    · intro w _ h
      simp [condProb,hesec,h]
    · simp
  have high : msgValue D sH = payoffAt D sH b := msg_eq D _ _ fun c => by
    by_cases h : c = b
    · rw [h]
    · exact (hr c h).le
  have pure : msgValue D e = payoffAt D e b := msg_eq D _ _ fun c => by
    rw [pay,pay]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (D.μ0_pos _).le hδ.le)
    by_cases h : c = b
    · rw [h]
    · exact (D.aStar_unique _ _ h).le
  have heL := heSub.trans inter_subset_left
  have heH := heSub.trans inter_subset_right
  refine ⟨σ,?_,?_⟩
  · rw [hσ πL sL ‹_› heL,pure,msg_eq D sL (a sL) (ha sL)]
    have hrest := le_ciSup (Set.finite_range (payoffAt D (sL \ e))).bddAbove (a sL)
    change payoffAt D (sL \ e) (a sL) ≤ msgValue D (sL \ e) at hrest
    rw [payoff_sdiff D _ _ heL he,pay] at hrest
    rw [pay]
    have hgain := mul_lt_mul_of_pos_left (D.aStar_unique ω _ hw) (mul_pos (D.μ0_pos ω) hδ)
    dsimp [b]; linarith
  · rw [hσ πH sH ‹_› heH,pure,high,msg_eq D (sH \ e) b (fun c => ?_)]
    · rw [payoff_sdiff D _ _ heH he]; ring
    · simp only [payoff_sdiff D _ _ heH he,pay]
      exact hopt c
