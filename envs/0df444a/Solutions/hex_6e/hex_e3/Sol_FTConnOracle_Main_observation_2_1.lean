-- Prove2me | solution 1 for FTConnOracle.Main.observation_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:44.679836+00:00
-- url     : https://prove2.me/submissions/45fbbdb3-35f3-454a-910f-c7ff278d4582

import Definitions.hex_9c.hex_99.Def_FTConnOracle_Main_Oracle

set_option autoImplicit false
open FTConnOracle.Main

private theorem a179_mem_cut {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ delta G S ↔ e ∈ edges G ∧ ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v) := by
  classical
  simp [delta, cutEdges]

private theorem a179_edge_mem {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    s(u, v) ∈ edges G ↔ G.Adj u v := by
  classical
  simp [edges]

private theorem a179_reach_preserves {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n))
    (hcross : ∀ u ∈ S, ∀ v, v ∉ S → ¬ G.Adj u v)
    {u v : Fin n} (h : G.Reachable u v) : u ∈ S → v ∈ S := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact id
  | @cons u w v hadj p ih =>
    intro hu
    apply ih
    by_contra hw
    exact hcross u hu w hw hadj

private theorem a179_no_cross {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    ∀ u ∈ S, ∀ v, v ∉ S → ¬ (removeEdges G (delta G S)).Adj u v := by
  classical
  intro u hu v hv hadj
  have h := (SimpleGraph.deleteEdges_adj).mp hadj
  apply h.2
  exact (a179_mem_cut G S _).mpr ⟨(a179_edge_mem G u v).mpr h.1, u, hu, v, hv, rfl⟩

private theorem a179_compatible_reach {n : ℕ} {α : Type}
    (Enc : SimpleGraph (Fin n) → α) (f : ℕ) (hc : IsCutCompatible Enc f)
    (G H : SimpleGraph (Fin n)) (henc : Enc G = Enc H)
    (F : Finset (Sym2 (Fin n))) (hFG : F ⊆ edges G) (hFH : F ⊆ edges H)
    (hf : F.card ≤ f) (u v : Fin n)
    (huv : (removeEdges G F).Reachable u v) : (removeEdges H F).Reachable u v := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun z => (removeEdges H F).Reachable u z
  have hS (z : Fin n) : z ∈ S ↔ (removeEdges H F).Reachable u z := by simp [S]
  have hcutF : delta H S ⊆ F := by
    intro e he
    rcases (a179_mem_cut H S e).mp he with ⟨heH, a, ha, b, hb, rfl⟩
    by_contra heF
    have hab : (removeEdges H F).Adj a b := by
      exact (SimpleGraph.deleteEdges_adj).mpr ⟨(a179_edge_mem H a b).mp heH, heF⟩
    exact hb ((hS b).mpr (((hS a).mp ha).trans hab.reachable))
  have hsame : delta G S = delta H S :=
    hc H G henc.symm S (hcutF.trans hFG) ((Finset.card_le_card hcutF).trans hf)
  have hno : ∀ a ∈ S, ∀ b, b ∉ S → ¬ (removeEdges G F).Adj a b := by
    intro a ha b hb hab
    have h := (SimpleGraph.deleteEdges_adj).mp hab
    apply h.2
    apply hcutF
    rw [← hsame]
    exact (a179_mem_cut G S _).mpr ⟨(a179_edge_mem G a b).mpr h.1, a, ha, b, hb, rfl⟩
  exact (hS v).mp (a179_reach_preserves (removeEdges G F) S hno huv
    ((hS u).mpr SimpleGraph.Reachable.rfl))

theorem solution {n : ℕ} (hn : 2 ≤ n) {α : Type} (Enc : SimpleGraph (Fin n) → α)
    (f : ℕ) :
    AdmitsDecoder Enc f ↔ IsCutCompatible Enc f := by
  classical
  constructor
  · rintro ⟨Dec, hDec⟩ G H henc S hsub hcard
    have hGsub : delta G S ⊆ edges G := Finset.filter_subset _ _
    have heq : (removeEdges G (delta G S)).Reachable =
        (removeEdges H (delta G S)).Reachable := by
      rw [← hDec G (delta G S) hGsub hcard, ← hDec H (delta G S) hsub hcard, henc]
    apply Finset.Subset.antisymm
    · intro e he
      rcases (a179_mem_cut H S e).mp he with ⟨heH, u, hu, v, hv, rfl⟩
      by_contra hF
      have hadj : (removeEdges H (delta G S)).Adj u v :=
        (SimpleGraph.deleteEdges_adj).mpr ⟨(a179_edge_mem H u v).mp heH, hF⟩
      have hr : (removeEdges G (delta G S)).Reachable u v := by
        rw [heq]
        exact hadj.reachable
      exact hv (a179_reach_preserves _ S (a179_no_cross G S) hr hu)
    · intro e he
      rcases (a179_mem_cut G S e).mp he with ⟨_, u, hu, v, hv, heuv⟩
      exact (a179_mem_cut H S e).mpr ⟨hsub he, u, hu, v, hv, heuv⟩
  · intro hc
    let Dec : α → Finset (Sym2 (Fin n)) → Fin n → Fin n → Prop :=
      fun a F u v => ∃ G : SimpleGraph (Fin n),
        Enc G = a ∧ F ⊆ edges G ∧ F.card ≤ f ∧ (removeEdges G F).Reachable u v
    refine ⟨Dec, ?_⟩
    intro G F hFG hf
    funext u v
    apply propext
    constructor
    · rintro ⟨H, henc, hFH, _, huv⟩
      exact a179_compatible_reach Enc f hc H G henc F hFH hFG hf u v huv
    · intro huv
      exact ⟨G, rfl, hFG, hf, huv⟩

