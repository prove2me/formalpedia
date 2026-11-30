-- Prove2me | solution 1 for BipartiteVRM.Competitive.Proof.step_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:11.456739+00:00
-- url     : https://prove2.me/submissions/7ef16844-61fb-4282-97db-64ea7a98151e

import Theorems.hex_af.hex_8e.Thm_BipartiteVRM_Competitive_Proof_engine_inv

set_option autoImplicit false

open Classical
open BipartiteVRM.Competitive

namespace STEPaux

theorem state_succ {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ) :
    state I γ tie (n + 1) = if halted I γ (state I γ tie n) then state I γ tie n
      else step I γ tie (history I γ tie n) (state I γ tie n) := by
  unfold state
  rw [history]
  split_ifs <;> simp

theorem prepared_eq {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (b : View) :
    ∃ c : View, prepared I γ b = reveal I c ∧ b.clock ≤ c.clock ∧ c.inserted = b.inserted ∧
      c.off = b.off ∧ c.output = b.output ∧ c.cache = b.cache := by
  unfold prepared
  simp only
  split_ifs with h
  · exact ⟨b, rfl, le_refl _, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨b, rfl, le_refl _, rfl, rfl, rfl, rfl⟩
    · rename_i t _
      refine ⟨{ reveal I b with clock := max (reveal I b).clock t }, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [reveal]

theorem reveal_inserted {X : Type*} [MetricSpace X] (I : Input X) (c : View) :
    (reveal I c).inserted = c.inserted := by simp [reveal]
theorem reveal_off {X : Type*} [MetricSpace X] (I : Input X) (c : View) :
    (reveal I c).off = c.off := by simp [reveal]
theorem reveal_output {X : Type*} [MetricSpace X] (I : Input X) (c : View) :
    (reveal I c).output = c.output := by simp [reveal]
theorem reveal_cache {X : Type*} [MetricSpace X] (I : Input X) (c : View) :
    (reveal I c).cache = c.cache := by simp [reveal]
theorem reveal_clock {X : Type*} [MetricSpace X] (I : Input X) (c : View) :
    (reveal I c).clock = c.clock := by simp [reveal]

theorem reveal_arrival {X : Type*} [MetricSpace X] (I : Input X) (c : View) (v : Vertex)
    (hv : v ∈ I.items) (ha : I.arrival v ≤ c.clock) : (reveal I c).arrival v = I.arrival v := by
  simp [reveal, Input.arrived, hv, ha]

theorem reveal_distance {X : Type*} [MetricSpace X] (I : Input X) (c : View) (u v : Vertex)
    (hu : u ∈ I.items) (hua : I.arrival u ≤ c.clock)
    (hv : v ∈ I.items) (hva : I.arrival v ≤ c.clock) :
    (reveal I c).distance u v = dist (I.location u) (I.location v) := by
  simp [reveal, Input.arrived, hv, hva, hu, hua]

theorem freeRequests_congr (b c : View) (h1 : b.inserted = c.inserted) (h2 : b.off = c.off) :
    b.freeRequests = c.freeRequests := by
  unfold View.freeRequests; rw [h1, h2]

theorem mem_listsUpTo (A : Finset Vertex) : ∀ (n : ℕ) (P : List Vertex), P ∈ listsUpTo A n →
    ∀ v ∈ P, v ∈ A
  | 0, P, hP => by simp [listsUpTo] at hP; subst hP; simp
  | n + 1, P, hP => by
    intro v hv
    simp only [listsUpTo, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_product] at hP
    rcases hP with hP | ⟨⟨w, Q⟩, ⟨hw, hQ⟩, rfl⟩
    · subst hP; simp at hv
    · simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hw
      · exact mem_listsUpTo A n Q hQ v hv

theorem mem_pathEdges {P : List Vertex} {e : Edge} (he : e ∈ pathEdges P) :
    (Sum.inl e.1 : Vertex) ∈ P ∧ (Sum.inr e.2 : Vertex) ∈ P := by
  simp only [pathEdges, List.mem_toFinset, List.mem_filterMap] at he
  obtain ⟨⟨u, w⟩, huw, hpe⟩ := he
  have hu : u ∈ P := (List.of_mem_zip huw).1
  have hw : w ∈ P := List.mem_of_mem_tail (List.of_mem_zip huw).2
  rcases u with u | u <;> rcases w with w | w <;> simp [pairEdge] at hpe <;> subst hpe
  · exact ⟨hu, hw⟩
  · exact ⟨hw, hu⟩

end STEPaux

open STEPaux in
theorem solution {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (n : ℕ) :
    ((state I γ tie (n + 1)).off = (state I γ tie n).off ∧
      (state I γ tie (n + 1)).output = (state I γ tie n).output) ∨
    ∃ (r s : ℕ) (P : List Vertex),
      Augmenting (state I γ tie n).inserted (state I γ tie n).off r P ∧
      terminal P = some s ∧
      (state I γ tie (n + 1)).off = augment (state I γ tie n).off P ∧
      (state I γ tie (n + 1)).output =
        (state I γ tie n).output ++ [⟨r, s, (state I γ tie (n + 1)).clock⟩] ∧
      netCost (edgeDistance I) γ (state I γ tie n).off P ≤
        γ * ((state I γ tie (n + 1)).clock - I.arrival (.inl r)) := by
  obtain ⟨hSV, hCV, hdat, hdist, -, -⟩ := Proof.engine_inv I γ hγ tie n
  rw [state_succ]
  set b := state I γ tie n with hb
  by_cases hh : halted I γ b
  · left; simp [hh]
  rw [if_neg hh]
  obtain ⟨c, hp, hclk, hins, hoff, hout, hcache⟩ := prepared_eq I γ b
  have hpins : (prepared I γ b).inserted = b.inserted := by rw [hp, reveal_inserted, hins]
  have hpoff : (prepared I γ b).off = b.off := by rw [hp, reveal_off, hoff]
  have hpout : (prepared I γ b).output = b.output := by rw [hp, reveal_output, hout]
  have hpcache : (prepared I γ b).cache = b.cache := by rw [hp, reveal_cache, hcache]
  have hpclk : (prepared I γ b).clock = c.clock := by rw [hp, reveal_clock]
  -- data agreement on p
  have hitems : ∀ v ∈ b.inserted, v ∈ I.items := fun v hv => hSV.2.1 (hSV.1 hv)
  have hparr : ∀ v ∈ b.inserted, (prepared I γ b).arrival v = I.arrival v := by
    intro v hv; rw [hp]; exact reveal_arrival I c v (hitems v hv) ((hdat v hv).1.trans hclk)
  have hpdist : ∀ u ∈ b.inserted, ∀ v ∈ b.inserted,
      (prepared I γ b).distance u v = dist (I.location u) (I.location v) := by
    intro u hu v hv; rw [hp]
    exact reveal_distance I c u v (hitems u hu) ((hdat u hu).1.trans hclk)
      (hitems v hv) ((hdat v hv).1.trans hclk)
  unfold step
  simp only
  set p := prepared I γ b with hpdef
  split_ifs with hne
  swap
  · left; exact ⟨hpoff, hpout⟩
  generalize hev : (tie.event (history I γ tie n) p (choices γ p) hne) = ev
  obtain ⟨e, he⟩ := ev
  simp only
  rcases e with v | r
  · rcases v with r | s
    · left; simp [applyEvent, hpoff, hpout]
    · left; simp [applyEvent, recache, hpoff, hpout]
  · -- augmentation
    have hr : r ∈ p.freeRequests ∧ p.ready γ r := by
      simp only [choices, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at he
      rcases he with ⟨_, _, h⟩ | ⟨r', hr', h⟩
      · cases h
      · cases h; exact hr'
    cases hc : p.cache r with
    | none => left; simp [applyEvent, hc, hpoff, hpout]
    | some P =>
      cases ht : terminal P with
      | none => left; simp [applyEvent, hc, ht, hpoff, hpout]
      | some s =>
        right
        have hfree : r ∈ b.freeRequests := by
          rw [← freeRequests_congr p b (by rw [hpins]) (by rw [hpoff])]; exact hr.1
        have hcb : b.cache r = some P := by rw [← hpcache]; exact hc
        have hmin := (hCV r hfree).2 P hcb
        have haug : P ∈ augmentingPaths b.inserted b.off r := by
          unfold minimumPaths at hmin; simp only [Finset.mem_filter] at hmin; exact hmin.1
        have hAug : Augmenting b.inserted b.off r P := by
          unfold augmentingPaths at haug; simp only [Finset.mem_filter] at haug; exact haug.2
        have hPA : ∀ v ∈ P, v ∈ b.inserted := by
          unfold augmentingPaths at haug; simp only [Finset.mem_filter] at haug
          exact mem_listsUpTo _ _ _ haug.1
        have hrins : (Sum.inl r : Vertex) ∈ b.inserted := by
          apply hPA; exact List.mem_of_mem_head? hAug.2.1
        have hTA : ∀ e ∈ pathEdges P, p.edgeTA e = edgeDistance I e := by
          intro e he
          obtain ⟨h1, h2⟩ := mem_pathEdges he
          have h1' := hPA _ h1
          have h2' := hPA _ h2
          simp only [View.edgeTA, edgeDistance, taDistance]
          rw [hpdist _ h1' _ h2', hparr _ h1', hparr _ h2']
        have hnet : netCost p.edgeTA γ p.off P = netCost (edgeDistance I) γ b.off P := by
          unfold netCost
          rw [hpoff]
          congr 1
          · congr 1
            exact Finset.sum_congr rfl (fun e he => hTA e (Finset.mem_sdiff.mp he).1)
          · exact Finset.sum_congr rfl (fun e he => hTA e (Finset.mem_inter.mp he).1)
        have hready := hr.2.2
        simp only [View.phi, hc] at hready
        have hready' := WithTop.coe_le_coe.mp hready
        rw [hnet, hparr _ hrins] at hready'
        refine ⟨r, s, P, hAug, ht, ?_, ?_, ?_⟩
        · simp [applyEvent, hc, ht, recache, hpoff]
        · simp [applyEvent, hc, ht, recache, hpout]
        · simpa [applyEvent, hc, ht, recache] using hready'
