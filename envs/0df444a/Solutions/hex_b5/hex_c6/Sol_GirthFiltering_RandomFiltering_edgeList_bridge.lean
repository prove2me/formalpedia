-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.edgeList_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:25.128783+00:00
-- url     : https://prove2.me/submissions/014fdff9-ad95-4099-ade6-4d10c13399ae

import Theorems.hex_e2.hex_17.Thm_GirthFiltering_RandomFiltering_listGraph_api
open scoped ENNReal
open GirthFiltering.RandomFiltering

namespace EdgeListBridgeAux

theorem cyc_iff (G : WeightedGraph) (f : Fin G.q → ActiveEdge)
    (hu : ∀ e, (f e).u = (G.tail e).val) (hv : ∀ e, (f e).v = (G.head e).val)
    (p : Fin G.q → Bool) :
    ListCyclic (((List.finRange G.q).filter p).map f) ↔
      ∃ C : Cycle G, ∀ i, p (C.edge i) = true := by
  set l := (List.finRange G.q).filter p with hl
  have nd : l.Nodup := (List.nodup_finRange G.q).filter p
  have hlen : (l.map f).length = l.length := List.length_map _
  have hget : ∀ k : Fin (l.map f).length, (l.map f).get k = f (l.get (k.cast hlen)) := by
    intro k; simp [List.get_eq_getElem]
  constructor
  · rintro ⟨C'⟩
    let E : Fin C'.length → Fin G.q := fun i => l.get ((C'.edge i).cast hlen)
    have hE : ∀ i, (l.map f).get (C'.edge i) = f (E i) := fun i => hget _
    have hinc : ∀ i : Fin C'.length,
        ((G.tail (E i)).val = C'.vertex i ∧
          (G.head (E i)).val = C'.vertex ⟨(i.val + 1) % C'.length, Nat.mod_lt _ C'.positive⟩) ∨
        ((G.head (E i)).val = C'.vertex i ∧
          (G.tail (E i)).val = C'.vertex ⟨(i.val + 1) % C'.length, Nat.mod_lt _ C'.positive⟩) := by
      intro i
      have h := C'.incident i
      rw [hE i] at h
      unfold ActiveEdge.Joins at h
      rw [hu, hv] at h
      exact h
    have hb : ∀ i, C'.vertex i < G.n := by
      intro i
      rcases hinc i with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [← h1]; exact (G.tail _).isLt
      · rw [← h1]; exact (G.head _).isLt
    refine ⟨⟨C'.length, C'.positive, fun i => ⟨C'.vertex i, hb i⟩, E, ?_, ?_, ?_⟩, ?_⟩
    · intro a b h
      exact C'.vertices_distinct (congrArg Fin.val h)
    · intro a b h
      have h2 := (nd.get_inj_iff).mp h
      apply C'.edges_distinct
      ext
      have := congrArg Fin.val h2
      simpa using this
    · intro i
      dsimp only
      rcases hinc i with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
    · intro i
      have hm : E i ∈ l := List.get_mem _ _
      rw [hl, List.mem_filter] at hm
      exact hm.2
  · rintro ⟨C, hp⟩
    have hmem : ∀ i, ∃ k : Fin l.length, l.get k = C.edge i := by
      intro i
      apply List.mem_iff_get.mp
      rw [hl, List.mem_filter]
      exact ⟨List.mem_finRange _, hp i⟩
    choose K hK using hmem
    have hE : ∀ i, (l.map f).get ((K i).cast hlen.symm) = f (C.edge i) := by
      intro i; rw [hget]; rw [← hK i]; rfl
    refine ⟨⟨C.length, C.positive, fun i => (C.vertex i).val, fun i => (K i).cast hlen.symm,
      ?_, ?_, ?_⟩⟩
    · intro a b h
      exact C.vertices_distinct (Fin.ext h)
    · intro a b h
      apply C.edges_distinct
      have : K a = K b := by
        ext; have := congrArg Fin.val h; simpa using this
      rw [← hK a, ← hK b, this]
    · intro i
      rw [hE i]
      have h := C.incident i
      dsimp only at h
      unfold ActiveEdge.Joins
      rw [hu, hv]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
      · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩

theorem ereal_eq_of_lower (a b : EReal) (h : ∀ t : ℝ, (t : EReal) ≤ a ↔ (t : EReal) ≤ b) :
    a = b := by
  apply le_antisymm
  · by_contra hc
    push Not at hc
    obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    exact absurd ((h t).mp h2.le) (not_le.mpr h1)
  · by_contra hc
    push Not at hc
    obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    exact absurd ((h t).mpr h2.le) (not_le.mpr h1)

theorem crit_char (G : WeightedGraph) (Y : Fin G.q → EReal) (t : ℝ) :
    (t : EReal) ≤ criticalThreshold G Y ↔ ∃ C : Cycle G, ∀ i, (t : EReal) ≤ Y (C.edge i) := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    let M : EReal := (Finset.univ.filter (fun e => Y e < (t : EReal))).sup Y
    have hM : M < (t : EReal) := by
      rw [Finset.sup_lt_iff (EReal.bot_lt_coe t)]
      intro e he
      exact (Finset.mem_filter.mp he).2
    have hle : criticalThreshold G Y ≤ M := by
      unfold criticalThreshold
      apply iSup_le
      intro C
      obtain ⟨i, hi⟩ := hne C
      unfold bottleneck
      exact le_trans (iInf_le _ i)
        (Finset.le_sup (f := Y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    exact absurd (lt_of_le_of_lt (le_trans h hle) hM) (lt_irrefl _)
  · rintro ⟨C, hC⟩
    unfold criticalThreshold
    exact le_iSup_of_le C (le_iInf hC)

end EdgeListBridgeAux

open EdgeListBridgeAux in
theorem solution (G : WeightedGraph) :
    (∀ (X : Fin G.q → ℝ) (p : Fin G.q → Bool),
      ListCyclic (((List.finRange G.q).filter p).map
        (fun e => (⟨e.val, (G.tail e).val, (G.head e).val, G.weight e, X e⟩ : ActiveEdge))) ↔
      ∃ C : Cycle G, ∀ i, p (C.edge i) = true) ∧
    (∀ (Y : Fin G.q → EReal) (t : ℝ),
      (t : EReal) ≤ criticalThreshold G Y ↔ ∃ C : Cycle G, ∀ i, (t : EReal) ≤ Y (C.edge i)) ∧
    (∀ X : Fin G.q → ℝ,
      listThreshold (edgeList G X) = criticalThreshold G (fun e => (X e : EReal))) ∧
    (∀ X : Fin G.q → ℝ,
      criticalThreshold G (fun e => (X e : EReal)) = filterThreshold G X ∧
      ∀ t : ℝ, (t : EReal) ≤ criticalThreshold G (fun e => (X e : EReal)) ↔
        Survives G X t) := by
  have h1 : ∀ (X : Fin G.q → ℝ) (p : Fin G.q → Bool),
      ListCyclic (((List.finRange G.q).filter p).map
        (fun e => (⟨e.val, (G.tail e).val, (G.head e).val, G.weight e, X e⟩ : ActiveEdge))) ↔
      ∃ C : Cycle G, ∀ i, p (C.edge i) = true :=
    fun X p => cyc_iff G _ (fun _ => rfl) (fun _ => rfl) p
  have hsurv : ∀ (X : Fin G.q → ℝ) (t : ℝ),
      (t : EReal) ≤ criticalThreshold G (fun e => (X e : EReal)) ↔ Survives G X t := by
    intro X t
    rw [crit_char]
    unfold Survives
    simp only [EReal.coe_le_coe_iff]
  refine ⟨h1, crit_char G, ?_, ?_⟩
  · intro X
    apply ereal_eq_of_lower
    intro t
    rw [(listGraph_api.2.2.2.1) (edgeList G X) t, hsurv]
    have hL : edgeList G X = (List.finRange G.q).map
        (fun e => (⟨e.val, (G.tail e).val, (G.head e).val, G.weight e, X e⟩ : ActiveEdge)) := by
      unfold edgeList; rw [List.ofFn_eq_map]
    rw [hL, List.filter_map]
    have := h1 X (fun e => decide (t ≤ X e))
    have hc : (fun e => decide (t ≤ X e)) =
        ((fun e : ActiveEdge => decide (t ≤ e.label)) ∘
          (fun e => (⟨e.val, (G.tail e).val, (G.head e).val, G.weight e, X e⟩ : ActiveEdge))) := by
      funext e; rfl
    rw [← hc, this]
    unfold Survives
    simp
  · intro X
    refine ⟨?_, hsurv X⟩
    apply ereal_eq_of_lower
    intro t
    unfold filterThreshold
    constructor
    · intro ht
      exact le_sSup ⟨t, (hsurv X t).mp ht, rfl⟩
    · intro ht
      refine le_trans ht (sSup_le ?_)
      rintro u ⟨t', ht', rfl⟩
      exact (hsurv X t').mpr ht'
