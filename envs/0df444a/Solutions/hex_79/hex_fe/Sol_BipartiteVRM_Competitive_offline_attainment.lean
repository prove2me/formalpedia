-- Prove2me | solution 1 for BipartiteVRM.Competitive.offline_attainment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:56:37.602599+00:00
-- url     : https://prove2.me/submissions/ffa351fc-c598-478b-96a3-b6fae7922004

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open BipartiteVRM.Competitive

namespace OFFaux

theorem edge_nonneg {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    0 ≤ edgeDistance I e := by
  unfold edgeDistance taDistance; positivity

theorem md_nonneg {X : Type*} [MetricSpace X] (I : Input X) (M : Matching) :
    0 ≤ matchingDistance I M :=
  Finset.sum_nonneg (fun e _ => edge_nonneg I e)

theorem cost_ge {X : Type*} [MetricSpace X] (I : Input X) (M : Matching) (τ : Edge → ℝ)
    (h : FeasibleTimes I M τ) : matchingDistance I M ≤ totalCost I M τ := by
  unfold matchingDistance totalCost
  apply Finset.sum_le_sum
  intro e he
  have hτ := h e he
  unfold edgeDistance taDistance
  have h1 := le_trans (le_max_left _ _) hτ
  have h2 := le_trans (le_max_right _ _) hτ
  have : |I.arrival (Sum.inl e.1) - I.arrival (Sum.inr e.2)| ≤
      (τ e - I.arrival (Sum.inl e.1)) + (τ e - I.arrival (Sum.inr e.2)) := by
    rw [abs_le]; constructor <;> linarith
  linarith

noncomputable def tmax {X : Type*} (I : Input X) : Edge → ℝ :=
  fun e => max (I.arrival (.inl e.1)) (I.arrival (.inr e.2))

theorem tmax_feasible {X : Type*} (I : Input X) (M : Matching) :
    FeasibleTimes I M (tmax I) := fun _ _ => le_refl _

theorem cost_tmax {X : Type*} [MetricSpace X] (I : Input X) (M : Matching) :
    totalCost I M (tmax I) = matchingDistance I M := by
  unfold totalCost matchingDistance tmax edgeDistance taDistance
  apply Finset.sum_congr rfl
  intro e _
  rcases le_total (I.arrival (.inl e.1)) (I.arrival (.inr e.2)) with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

theorem offlineInf_eq {X : Type*} [MetricSpace X] (I : Input X) (M : Matching)
    (hM : IsOptimal I M) : offlineInf I = ENNReal.ofReal (matchingDistance I M) := by
  apply le_antisymm
  · unfold offlineInf
    refine iInf_le_of_le M (iInf_le_of_le hM.1 (iInf_le_of_le (tmax I)
      (iInf_le_of_le (tmax_feasible I M) ?_)))
    rw [cost_tmax]
  · unfold offlineInf
    refine le_iInf fun N => le_iInf fun hN => le_iInf fun σ => le_iInf fun hσ => ?_
    exact ENNReal.ofReal_le_ofReal (le_trans (hM.2 N hN) (cost_ge I N σ hσ))

theorem OPT_eq {X : Type*} [MetricSpace X] (I : Input X) (M : Matching)
    (hM : IsOptimal I M) : OPT I = matchingDistance I M := by
  unfold OPT
  rw [offlineInf_eq I M hM, ENNReal.toReal_ofReal (md_nonneg I M)]

theorem exists_perfect {X : Type*} (I : Input X) : ∃ M, IsPerfect I M := by
  classical
  let e : I.requests ≃ I.servers := Finset.equivOfCardEq I.balanced
  refine ⟨I.requests.attach.image (fun r => (r.1, (e r).1)), ?_, ?_, ?_⟩
  · unfold IsMatching TwoStageMatch.IsMatching
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_attach, true_and] at hx
      obtain ⟨r, rfl⟩ := hx
      exact ⟨trivial, r.2, (e r).2⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_image, Finset.mem_attach, true_and] at hx hy
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨r', rfl⟩ := hy
      have : r = r' := Subtype.ext hxy
      subst this; rfl
    · intro x hx y hy hxy
      simp only [Finset.mem_image, Finset.mem_attach, true_and] at hx hy
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨r', rfl⟩ := hy
      have h' : e r = e r' := Subtype.ext hxy
      have := e.injective h'
      subst this; rfl
  · ext r
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨x, ⟨r', rfl⟩, rfl⟩; exact r'.2
    · intro hr; exact ⟨_, ⟨⟨r, hr⟩, rfl⟩, rfl⟩
  · ext s
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨x, ⟨r', rfl⟩, rfl⟩; exact (e r').2
    · intro hs
      refine ⟨_, ⟨e.symm ⟨s, hs⟩, rfl⟩, ?_⟩
      simp

theorem exists_optimal {X : Type*} [MetricSpace X] (I : Input X) : ∃ M, IsOptimal I M := by
  classical
  let P := (I.requests ×ˢ I.servers).powerset.filter (fun M => IsPerfect I M)
  have hsub : ∀ M, IsPerfect I M → M ∈ P := by
    intro M hM
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, hM⟩
    intro x hx
    have := hM.1.1 x hx
    exact Finset.mem_product.2 ⟨this.2.1, this.2.2⟩
  obtain ⟨M0, hM0⟩ := exists_perfect I
  obtain ⟨M, hMP, hmin⟩ := Finset.exists_min_image P (matchingDistance I) ⟨M0, hsub M0 hM0⟩
  exact ⟨M, (Finset.mem_filter.1 hMP).2, fun N hN => hmin N (hsub N hN)⟩

end OFFaux

theorem solution {X : Type*} [MetricSpace X] (I : Input X) :
    OfflineAttained I ∧ ∃ Mstar, IsOptimal I Mstar := by
  obtain ⟨M, hM⟩ := OFFaux.exists_optimal I
  have hOPT := OFFaux.OPT_eq I M hM
  refine ⟨⟨?_, ?_, M, OFFaux.tmax I, hM.1, OFFaux.tmax_feasible I M, ?_, ?_⟩, M, hM⟩
  · rw [OFFaux.offlineInf_eq I M hM]; exact ENNReal.ofReal_ne_top
  · rw [hOPT]; exact OFFaux.md_nonneg I M
  · rw [OFFaux.cost_tmax, hOPT]
  · intro N σ hN hσ
    rw [hOPT]
    exact le_trans (hM.2 N hN) (OFFaux.cost_ge I N σ hσ)
