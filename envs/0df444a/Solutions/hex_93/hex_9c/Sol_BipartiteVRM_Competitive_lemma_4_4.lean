-- Prove2me | solution 1 for BipartiteVRM.Competitive.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:33:18.816386+00:00
-- url     : https://prove2.me/submissions/50b2528f-40b0-4785-98b7-6f03440d215b

import Theorems.hex_66.hex_b7.Thm_BipartiteVRM_Competitive_Proof_stable_facts
import Theorems.hex_df.hex_31.Thm_BipartiteVRM_Competitive_Proof_walk_facts

set_option autoImplicit false

open Classical MeasureTheory
open BipartiteVRM.Competitive

namespace PW44Aux

theorem edgeDistance_nonneg {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    0 ≤ edgeDistance I e := by
  unfold edgeDistance taDistance; positivity

theorem arr_le {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    |I.arrival (.inl e.1) - I.arrival (.inr e.2)| ≤ edgeDistance I e := by
  unfold edgeDistance taDistance
  linarith [dist_nonneg (x := I.location (.inl e.1)) (y := I.location (.inr e.2))]

end PW44Aux

theorem solution {X : Type*} [MetricSpace X] (I : Input X)
    (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (Mstar : Matching)
    (hMstar : IsOptimal I Mstar) (t : ℝ) (ht : stable I γ tie t)
    (r : ℕ) (hr : r ∈ freeAt I γ tie t) (hcase : CaseTwo I γ tie Mstar t r) :
    age I (.inl r) t ≤ optimalLength I γ tie Mstar t r ∧
      ∀ v ∈ optimalPath I γ tie Mstar t r,
        age I v t / (γ + 1) ≤ optimalLength I γ tie Mstar t r := by
  classical
  obtain ⟨hA, hB, hC, hD, hE, -⟩ := Proof.stable_facts I γ hγ tie t ht.1
  have hrF := hr
  unfold freeAt at hrF
  rw [Finset.mem_filter] at hrF
  obtain ⟨hrR, hra, hrfree⟩ := hrF
  obtain ⟨hMsM, hRs, hSs⟩ := hMstar.1
  obtain ⟨hnd, hhead, hlen, ⟨s, hlast, hterm, hsS, hsfree, hverts, p, hle, hpsM, hpP⟩, hsub,
    hchain, hends, htri, -⟩ :=
    Proof.walk_facts I.requests I.servers (stateAt I γ tie t).off Mstar hC hMsM hRs hSs r hrR
      hrfree
  have hP : optimalPath I γ tie Mstar t r =
      optimalWalk (stateAt I γ tie t).off Mstar (I.requests.card + 1) r := rfl
  have hL : optimalLength I γ tie Mstar t r =
      ∑ e ∈ pathEdges (optimalWalk (stateAt I γ tie t).off Mstar (I.requests.card + 1) r) ∩ Mstar,
        edgeDistance I e := rfl
  obtain ⟨s', hterm', hs⟩ := hcase
  rw [hP] at hterm'
  rw [hL, hP]
  set b := stateAt I γ tie t with hb
  set P := optimalWalk b.off Mstar (I.requests.card + 1) r with hPdef
  have hss : s' = s := by rw [hterm] at hterm'; exact (Option.some.inj hterm').symm
  subst hss
  have hsatins : ∀ v, saturated b.off v → v ∈ b.inserted := by
    intro v hv
    cases v with
    | inl q =>
      simp only [saturated, Finset.mem_image] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact (hD e he).1
    | inr q =>
      simp only [saturated, Finset.mem_image] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact (hD e he).2
  have hrItem : (Sum.inl r : Vertex) ∈ I.items := by simp [Input.items, hrR]
  have hsItem : (Sum.inr s' : Vertex) ∈ I.items := by simp [Input.items, hsS]
  have hins : ∀ v ∈ P, v ∈ b.inserted := by
    intro v hv
    rcases hverts v hv with h | h | h
    · subst h; exact hA _ hrItem hra
    · subst h; exact hA _ hsItem hs
    · exact hsatins v h
  have hAug : Augmenting b.inserted b.off r P :=
    ⟨hnd, hhead, hrfree, ⟨s', hlast, hsfree⟩, hchain _ hins, hlen⟩
  have hlt := hE r hr P hAug
  set D := edgeDistance I with hDdef
  have hsd : pathEdges P \ b.off = pathEdges P ∩ Mstar := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨he, hn⟩
      refine ⟨he, ?_⟩
      have := hsub he
      simp only [Finset.mem_union, Finset.mem_sdiff] at this
      tauto
    · rintro ⟨he, hm⟩
      refine ⟨he, ?_⟩
      intro hM
      have := hsub he
      simp only [Finset.mem_union, Finset.mem_sdiff] at this
      tauto
  set Ds := ∑ e ∈ pathEdges P ∩ Mstar, D e with hDs
  set Dm := ∑ e ∈ pathEdges P ∩ b.off, D e with hDm
  have hnc : netCost D γ b.off P = γ * Ds - Dm := by
    unfold netCost; rw [hsd]
  rw [hnc] at hlt
  have hDm0 : 0 ≤ Dm := Finset.sum_nonneg (fun e _ => PW44Aux.edgeDistance_nonneg I e)
  have hsplit : ∑ e ∈ pathEdges P, D e = Ds + Dm := by
    rw [hDs, hDm, ← hsd, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hγ0 : 0 < γ := by linarith
  have hage_r : t - I.arrival (.inl r) ≤ Ds := by
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨by unfold age; exact hage_r, ?_⟩
  intro v hv
  have htr := htri I.arrival v hv
  have htr2 : ∑ e' ∈ pathEdges P, |I.arrival (.inl e'.1) - I.arrival (.inr e'.2)| ≤
      ∑ e' ∈ pathEdges P, D e' := Finset.sum_le_sum (fun e' _ => PW44Aux.arr_le I e')
  have hab := le_abs_self (I.arrival (.inl r) - I.arrival v)
  have hagev : t - I.arrival v ≤ (γ + 1) * Ds := by nlinarith
  unfold age
  rw [div_le_iff₀ (by linarith)]
  linarith
