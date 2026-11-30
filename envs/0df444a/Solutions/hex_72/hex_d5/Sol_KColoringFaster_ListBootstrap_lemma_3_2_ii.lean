-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.lemma_3_2_ii
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:23:52.731854+00:00
-- url     : https://prove2.me/submissions/20996120-f2c8-469f-a7a3-0292f387c85e

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms
import Definitions.hex_e0.hex_8e.Def_KColoringFaster_ListBootstrap_Normalization
import Definitions.hex_58.hex_3f.Def_KCF_Norm_N

open Classical

namespace KColoringFaster.ListBootstrap.L32ii
open KColoringFaster.ListBootstrap

variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem reach_succ {s t : PropState n} {m : ℕ} :
    PropReach G s (m+1) t ↔ ∃ u, PropReach G s m u ∧ PropStep G u t := Iff.rfl

theorem reach_zero {s t : PropState n} : PropReach G s 0 t ↔ t = s := Iff.rfl

/-- generic invariant principle -/
theorem reach_ind (P : PropState n → Prop) (s : PropState n) (h0 : P s)
    (hs : ∀ u t, P u → PropStep G u t → P t) : ∀ m t, PropReach G s m t → P t := by
  intro m; induction m with
  | zero => intro t ht; rw [reach_zero] at ht; subst ht; exact h0
  | succ m ih => intro t ht; obtain ⟨u, hu, hst⟩ := ht; exact hs u t (ih u hu) hst

theorem step_card {u t : PropState n} (h : PropStep G u t) : t.S.card + 1 = u.S.card := by
  obtain ⟨_, v, hv, c, _, hS, _⟩ := h
  rw [hS, Finset.card_erase_of_mem hv]
  have := Finset.card_pos.mpr ⟨v, hv⟩; omega

theorem part1 (L : Fin n → Finset ℕ) : ∀ m t, PropReach G (PropState.init L) m t → m + t.S.card = n := by
  intro m; induction m with
  | zero => intro t ht; rw [reach_zero] at ht; subst ht; simp [PropState.init]
  | succ m ih => intro t ht; obtain ⟨u, hu, hst⟩ := ht; have := ih u hu; have := step_card G hst; omega

theorem part2 (L : Fin n → Finset ℕ) : ∃ m t, PropReach G (PropState.init L) m t ∧ t.IsTerminal := by
  have key : ∀ k, ∀ m s, PropReach G (PropState.init L) m s → s.S.card = k →
      ∃ m t, PropReach G (PropState.init L) m t ∧ t.IsTerminal := by
    intro k; induction k with
    | zero =>
      intro m s hs hk; refine ⟨m, s, hs, Or.inr ?_⟩
      rintro ⟨v, hv, _⟩; rw [Finset.card_eq_zero] at hk; simp [hk] at hv
    | succ k ih =>
      intro m s hs hk
      by_cases hT : s.IsTerminal
      · exact ⟨m, s, hs, hT⟩
      · simp only [PropState.IsTerminal, not_or, not_not] at hT
        obtain ⟨hE, v, hv, c, hc⟩ := hT
        let t : PropState n := ⟨s.S.erase v, fun u => if u ∈ s.S ∧ G.Adj v u then s.L u \ {c} else s.L u⟩
        have hst : PropStep G s t := ⟨hE, v, hv, c, hc, rfl, rfl⟩
        exact ih (m+1) t ⟨s, hs, hst⟩ (by have := step_card G hst; omega)
  exact key _ 0 _ rfl rfl

theorem step_sub {u t : PropState n} (h : PropStep G u t) : ∀ v, t.L v ⊆ u.L v := by
  obtain ⟨_, v, hv, c, _, _, hL⟩ := h
  intro w; rw [hL]; dsimp only; split_ifs
  · exact Finset.sdiff_subset
  · exact le_rfl

theorem part3 (L : Fin n → Finset ℕ) : ∀ m t, PropReach G (PropState.init L) m t → ∀ v, t.L v ⊆ L v :=
  reach_ind G (fun t => ∀ v, t.L v ⊆ L v) _ (fun _ => le_rfl)
    (fun u t hu hst v => (step_sub G hst v).trans (hu v))

/-- invariant relative to a coloring -/
def CInv (c : Fin n → ℕ) (s : PropState n) : Prop :=
  ∀ v, (v ∈ s.S → c v ∈ s.L v) ∧ (v ∉ s.S → s.L v = {c v})

theorem cinv (L : Fin n → Finset ℕ) (c : Fin n → ℕ) (hc : IsListColoringOf G L c) :
    ∀ m t, PropReach G (PropState.init L) m t → CInv c t := by
  apply reach_ind G (CInv c)
  · intro v; exact ⟨fun _ => hc.1 v, fun h => absurd (Finset.mem_univ v) h⟩
  · intro u t hu hst
    obtain ⟨_, v, hv, c0, hc0, hS, hL⟩ := hst
    have hcv : c v = c0 := by have := (hu v).1 hv; rw [hc0] at this; simpa using this
    intro w
    rw [hS, hL]; dsimp only
    constructor
    · intro hw
      rw [Finset.mem_erase] at hw
      have hw1 := (hu w).1 hw.2
      split_ifs with h
      · rw [Finset.mem_sdiff]; refine ⟨hw1, ?_⟩
        rw [Finset.mem_singleton, ← hcv]; exact (hc.2 v w h.2).symm
      · exact hw1
    · intro hw
      rw [Finset.mem_erase, not_and_or, not_not] at hw
      split_ifs with h
      · rcases hw with hw | hw
        · subst hw; exact absurd h.2 (G.irrefl)
        · exact absurd h.1 hw
      · rcases hw with hw | hw
        · subst hw; rw [hc0, hcv]
        · exact (hu w).2 hw

theorem part4 (L : Fin n → Finset ℕ) : ∀ m t, PropReach G (PropState.init L) m t → t.HasEmpty →
    ¬ ∃ c, IsListColoringOf G L c := by
  rintro m t ht ⟨v, hv, he⟩ ⟨c, hc⟩
  have := (cinv G L c hc m t ht v).1 hv
  rw [he] at this; simp at this

/-- structural invariant on deleted vertices -/
def JInv (s : PropState n) : Prop :=
  ∀ u, u ∉ s.S → (∃ col, s.L u = {col}) ∧ ∀ w, G.Adj u w → Disjoint (s.L u) (s.L w)

theorem jinv (L : Fin n → Finset ℕ) : ∀ m t, PropReach G (PropState.init L) m t → JInv G t := by
  apply reach_ind G (JInv G)
  · intro u hu; exact absurd (Finset.mem_univ u) hu
  · intro u t hu hst
    have hsub := step_sub G hst
    obtain ⟨_, v, hv, c0, hc0, hS, hL⟩ := hst
    have hLv : t.L v = {c0} := by
      rw [hL]; dsimp only; rw [if_neg (fun h => G.irrefl h.2), hc0]
    intro x hx
    rw [hS, Finset.mem_erase, not_and_or, not_not] at hx
    rcases hx with hx | hx
    · subst hx
      refine ⟨⟨c0, hLv⟩, fun w hw => ?_⟩
      rw [hLv]
      by_cases hwS : w ∈ u.S
      · rw [hL]; dsimp only; rw [if_pos ⟨hwS, hw⟩]
        exact Finset.disjoint_singleton_left.mpr (by simp)
      · have := ((hu w hwS).2 x hw.symm)
        rw [hc0] at this
        exact (Finset.disjoint_of_subset_left (hsub w) this).symm
    · obtain ⟨⟨col, hcol⟩, hdis⟩ := hu x hx
      have hLx : t.L x = {col} := by
        rw [hL]; dsimp only; rw [if_neg (fun h => hx h.1), hcol]
      refine ⟨⟨col, hLx⟩, fun w hw => ?_⟩
      rw [hLx, ← hcol]
      exact Finset.disjoint_of_subset_right (hsub w) (hdis w hw)

theorem part5 (L : Fin n → Finset ℕ) (m : ℕ) (t : PropState n)
    (ht : PropReach G (PropState.init L) m t) (hT : t.IsTerminal) (hE : ¬ t.HasEmpty) :
    ¬ t.HasSingleton ∧
    (∀ c, IsListColoringOf G L c → IsResidualColoringOf G t c) ∧
    ((∃ φ, IsResidualColoringOf G t φ) ↔ ∃ c, IsListColoringOf G L c) ∧
    ∀ φ, IsResidualColoringOf G t φ →
      ∃! c : Fin n → ℕ, IsListColoringOf G L c ∧ ∀ v ∈ t.S, c v = φ v := by
  have hS : ¬ t.HasSingleton := by
    rcases hT with h | h
    · exact absurd h hE
    · exact h
  have hres : ∀ c, IsListColoringOf G L c → IsResidualColoringOf G t c := by
    intro c hc
    have hi := cinv G L c hc m t ht
    exact ⟨fun v hv => (hi v).1 hv, fun u _ v _ huv => hc.2 u v huv⟩
  have hJ := jinv G L m t ht
  have hsub := part3 G L m t ht
  let g : Fin n → ℕ := fun v => if h : ∃ col, t.L v = {col} then Classical.choose h else 0
  have hg : ∀ v, v ∉ t.S → t.L v = {g v} := by
    intro v hv
    have h := (hJ v hv).1
    simp only [g, dif_pos h]
    exact Classical.choose_spec h
  let ce : (Fin n → ℕ) → Fin n → ℕ := fun φ v => if v ∈ t.S then φ v else g v
  have ext : ∀ φ, IsResidualColoringOf G t φ → IsListColoringOf G L (ce φ) := by
    intro φ hφ
    have mem : ∀ v, ce φ v ∈ t.L v := by
      intro v
      by_cases h : v ∈ t.S
      · simp only [ce, if_pos h]; exact hφ.1 v h
      · simp only [ce, if_neg h]; rw [hg v h]; exact Finset.mem_singleton_self _
    refine ⟨fun v => hsub v (mem v), fun u v huv => ?_⟩
    by_cases hu : u ∈ t.S
    · by_cases hv : v ∈ t.S
      · have := hφ.2 u hu v hv huv
        simpa [ce, hu, hv] using this
      · intro heq
        have hd := (hJ v hv).2 u huv.symm
        have h1 := mem u; rw [heq] at h1
        exact Finset.disjoint_left.mp hd (mem v) h1
    · intro heq
      have hd := (hJ u hu).2 v huv
      have h1 := mem v; rw [← heq] at h1
      exact Finset.disjoint_left.mp hd (mem u) h1
  refine ⟨hS, hres, ⟨fun ⟨φ, hφ⟩ => ⟨_, ext φ hφ⟩, fun ⟨c, hc⟩ => ⟨c, hres c hc⟩⟩, ?_⟩
  intro φ hφ
  refine ⟨_, ⟨ext φ hφ, fun v hv => by simp [ce, hv]⟩, ?_⟩
  rintro c ⟨hc, hcφ⟩
  funext v
  by_cases hv : v ∈ t.S
  · simp [ce, hv, hcφ v hv]
  · simp only [ce, if_neg hv]
    have h1 := (cinv G L c hc m t ht v).2 hv
    rw [hg v hv] at h1; simpa using h1.symm

end KColoringFaster.ListBootstrap.L32ii

open KColoringFaster.ListBootstrap

theorem solution :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (m : ℕ) (t : PropState n),
      PropReach G (PropState.init L) m t → m + t.S.card = n) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ),
      ∃ m t, PropReach G (PropState.init L) m t ∧ t.IsTerminal) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (m : ℕ) (t : PropState n),
      PropReach G (PropState.init L) m t → ∀ v, t.L v ⊆ L v) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (m : ℕ) (t : PropState n),
      PropReach G (PropState.init L) m t → t.HasEmpty → ¬ ∃ c, IsListColoringOf G L c) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ) (m : ℕ) (t : PropState n),
      PropReach G (PropState.init L) m t → t.IsTerminal → ¬ t.HasEmpty →
        ¬ t.HasSingleton ∧
        (∀ c, IsListColoringOf G L c → IsResidualColoringOf G t c) ∧
        ((∃ φ, IsResidualColoringOf G t φ) ↔ ∃ c, IsListColoringOf G L c) ∧
        ∀ φ, IsResidualColoringOf G t φ →
          ∃! c : Fin n → ℕ, IsListColoringOf G L c ∧ ∀ v ∈ t.S, c v = φ v) ∧
    DetPolyComputes encList (fun _ => True) (fun I out =>
      ∃ m t, PropReach I.G (PropState.init I.L) m t ∧ t.IsTerminal ∧ out = encOutcome t) :=
  ⟨fun _ G L m t h => L32ii.part1 G L m t h,
   fun _ G L => L32ii.part2 G L,
   fun _ G L m t h => L32ii.part3 G L m t h,
   fun _ G L m t h => L32ii.part4 G L m t h,
   fun _ G L m t h hT hE => L32ii.part5 G L m t h hT hE,
   Norm.norm_detPoly⟩
