-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.repair_variable_gadgets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:17:57.11617+00:00
-- url     : https://prove2.me/submissions/2aabeeee-7fb7-4e5d-9ed6-3fe2d4208697

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget
import Theorems.hex_bb.hex_17.Thm_GraphIsoTesting_FixedGraph_gadget_vertex_degree
import Theorems.hex_41.hex_27.Thm_GraphIsoTesting_FixedGraph_exists_perm_respecting_classes
import Theorems.hex_ab.hex_5c.Thm_GraphIsoTesting_FixedGraph_edgeMismatch_le_of_eqOn
namespace GraphIsoTesting.FixedGraph
theorem REP_edgeMismatch_eq {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (π : Equiv.Perm V) :
    edgeMismatch G H π = (((G.edgeFinset.image (Sym2.map π)) \ H.edgeFinset) ∪
      (H.edgeFinset \ (G.edgeFinset.image (Sym2.map π)))).card := by
  unfold edgeMismatch
  convert rfl

theorem REP_card_bad_le {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (π : Equiv.Perm V) (S : Finset V)
    (hS : ∀ u ∈ S, G.degree u ≠ H.degree (π u)) : S.card ≤ 2 * edgeMismatch G H π := by
  rw [REP_edgeMismatch_eq]
  set T := G.edgeFinset.image (Sym2.map π) with hT
  set M := (T \ H.edgeFinset) ∪ (H.edgeFinset \ T) with hM
  have key : ∀ u ∈ S, ∃ e ∈ M, π u ∈ e := by
    intro u hu
    by_contra hno
    push Not at hno
    have hfil : T.filter (fun x => π u ∈ x) = H.edgeFinset.filter (fun x => π u ∈ x) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hux⟩
        refine ⟨?_, hux⟩
        by_contra hxH
        exact hno x (by rw [hM]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxH⟩)) hux
      · rintro ⟨hx, hux⟩
        refine ⟨?_, hux⟩
        by_contra hxT
        exact hno x (by rw [hM]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxT⟩)) hux
    have himg : T.filter (fun x => π u ∈ x) = (G.edgeFinset.filter (fun x => u ∈ x)).image (Sym2.map π) := by
      ext x
      simp only [hT, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hux⟩
        refine ⟨e, ⟨he, ?_⟩, rfl⟩
        obtain ⟨a, ha, hau⟩ := Sym2.mem_map.mp hux
        rw [π.injective hau] at ha; exact ha
      · rintro ⟨e, ⟨he, hue⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨u, hue, rfl⟩⟩
    have c1 : (T.filter (fun x => π u ∈ x)).card = G.degree u := by
      rw [himg, Finset.card_image_of_injective _ (Sym2.map.injective π.injective),
        ← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]
    have c2 : (H.edgeFinset.filter (fun x => π u ∈ x)).card = H.degree (π u) := by
      rw [← SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]
    exact hS u hu (by rw [← c1, ← c2, hfil])
  have hsub : S.image π ⊆ M.biUnion (fun e => Finset.univ.filter (fun w => w ∈ e)) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨e, he, hue⟩ := key u hu
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue⟩⟩
  have h2 : ∀ e : Sym2 V, (Finset.univ.filter (fun w => w ∈ e)).card ≤ 2 := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      calc (Finset.univ.filter (fun w => w ∈ s(a, b))).card ≤ ({a, b} : Finset V).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [Finset.mem_filter, Sym2.mem_iff] at hw
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hw.2
        _ ≤ 2 := Finset.card_le_two
  calc S.card = (S.image π).card := (Finset.card_image_of_injective _ π.injective).symm
    _ ≤ (M.biUnion (fun e => Finset.univ.filter (fun w => w ∈ e))).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ M, (Finset.univ.filter (fun w => w ∈ e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ M, 2 := Finset.sum_le_sum (fun e _ => h2 e)
    _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
def REP_cls {m k : ℕ} : GadgetVertex m k → Fin 3
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

def REP_f : Fin 3 → ℕ := ![2, 13, 4]

theorem REP_f_inj : Function.Injective REP_f := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [REP_f]

theorem REP_vertexDegree_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : vertexDegree G v = G.degree v := by
  unfold vertexDegree
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  convert rfl

theorem REP_deg {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A) (b : Fin m → Bit)
    (v : GadgetVertex m k) : vertexDegree (gadgetGraph A h b) v = REP_f (REP_cls v) := by
  obtain ⟨h1, h2, h3, h4⟩ := gadget_vertex_degree A h b
  rcases v with ((i | ⟨i, s⟩) | (j | ⟨j, a⟩))
  · exact h1 i
  · exact h2 i s
  · exact h3 j
  · exact h4 j a

theorem REP_degBound {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A) (b : Fin m → Bit) :
    DegreeBound (gadgetGraph A h b) 13 := by
  have hv : ∀ v, vertexDegree (gadgetGraph A h b) v ≤ 13 := by
    intro v; rw [REP_deg]; generalize REP_cls v = c; fin_cases c <;> simp [REP_f]
  unfold DegreeBound
  intro v
  have := hv v
  unfold vertexDegree at this
  convert this

def REP_c1 {m k : ℕ} : GadgetVertex m k → Option (Fin k)
  | .inl (.inr (i, _)) => some i
  | _ => none

def REP_c2 {m k : ℕ} (ρ : Equiv.Perm (Fin k)) : GadgetVertex m k → Option (Fin k)
  | .inl (.inr (i, _)) => some (ρ.symm i)
  | _ => none

def REP_phi {m k : ℕ} (ρ : Equiv.Perm (Fin k)) : Equiv.Perm (GadgetVertex m k) :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr ρ (Equiv.refl _))) (Equiv.refl _)

theorem REP_c2_phi {m k : ℕ} (ρ : Equiv.Perm (Fin k)) (v : GadgetVertex m k) :
    REP_c2 ρ (REP_phi ρ v) = REP_c1 v := by
  rcases v with ((i | ⟨i, s⟩) | (j | ⟨j, a⟩)) <;> simp [REP_c1, REP_c2, REP_phi]

theorem REP_anchor_adj {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A) (b : Fin m → Bit)
    (i : Fin k) (w : GadgetVertex m k) (hw : (gadgetGraph A h b).Adj (variableAnchor i) w) :
    ∃ t, w = valueVertex i t := by
  unfold gadgetGraph at hw
  rw [SimpleGraph.fromRel_adj] at hw
  obtain ⟨_, hw⟩ := hw
  rcases w with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;>
    simp [gadgetEdge, variableAnchor] at hw
  exact ⟨s', by rw [hw]; rfl⟩

theorem REP_spoke_adj {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A) (b : Fin m → Bit)
    (i : Fin k) (s : Bit) : (gadgetGraph A h b).Adj (variableAnchor i) (valueVertex i s) := by
  unfold gadgetGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨by simp [variableAnchor, valueVertex], Or.inl ?_⟩
  simp [gadgetEdge, variableAnchor, valueVertex]

end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph

theorem solution {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)
    (b : Fin m → Bit) (μ : Equiv.Perm (GadgetVertex m k))
    (hμ : RolePreserving μ) :
    ∃ ν : Equiv.Perm (GadgetVertex m k), VariablePreserving ν ∧
      gadgetMismatch A h b ν ≤ (1 + 4 * 13) * gadgetMismatch A h b μ := by
  classical
  have hanc : ∀ i : Fin k, ∃ i', μ (variableAnchor i) = variableAnchor (m := m) i' :=
    fun i => (hμ.1 (variableAnchor i)).mp ⟨i, rfl⟩
  choose ρf hρf using hanc
  have hρinj : Function.Injective ρf := by
    intro i j hij
    have : μ (variableAnchor i) = μ (variableAnchor j) := by rw [hρf, hρf, hij]
    have := μ.injective this
    simpa [variableAnchor] using this
  let ρ : Equiv.Perm (Fin k) := Equiv.ofBijective ρf (Finite.injective_iff_bijective.mp hρinj)
  have hρ : ∀ i, μ (variableAnchor i) = variableAnchor (m := m) (ρ i) := hρf
  have hcard : ∀ c : Option (Fin k), (Finset.univ.filter fun v => REP_c1 (m := m) v = c).card =
      (Finset.univ.filter fun v => REP_c2 (m := m) ρ v = c).card := by
    intro c
    refine Finset.card_nbij' (REP_phi ρ) (REP_phi ρ).symm ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      rw [REP_c2_phi]; exact hv
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      rw [← REP_c2_phi ρ, Equiv.apply_symm_apply]; exact hv
    · intro v _; simp
    · intro v _; simp
  obtain ⟨ν, hνc, hνμ⟩ := exists_perm_respecting_classes REP_c1 (REP_c2 ρ) hcard μ
  -- bad variables
  set B := Finset.univ.filter (fun i : Fin k => ∃ s, ∀ t, μ (valueVertex i s) ≠ valueVertex (m := m) (ρ i) t)
    with hBdef
  set S := Finset.univ.filter (fun v => REP_c2 ρ (μ v) ≠ REP_c1 v) with hSdef
  have hS : ∀ v, v ∉ S → ν v = μ v := by
    intro v hv
    apply hνμ
    by_contra hc
    exact hv (by rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩)
  have hSB : S ⊆ B.biUnion (fun i => ({valueVertex i 0, valueVertex i 1} : Finset (GadgetVertex m k))) := by
    intro v hv
    rw [hSdef, Finset.mem_filter] at hv
    have hv2 := hv.2
    rcases v with ((i | ⟨i, s⟩) | (j | ⟨j, a⟩))
    · exfalso
      have hm := (hμ.2 (.inl (.inl i)))
      revert hv2 hm
      rcases μ (.inl (.inl i)) with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;>
        simp [REP_c1, REP_c2, valueVertex]
    · rw [Finset.mem_biUnion]
      refine ⟨i, ?_, ?_⟩
      · rw [hBdef, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, s, fun t ht => hv2 ?_⟩
        have : μ (.inl (.inr (i, s))) = valueVertex (ρ i) t := ht
        rw [this]; simp [REP_c1, REP_c2, valueVertex]
      · have : s = 0 ∨ s = 1 := by fin_cases s <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases this with rfl | rfl <;> simp [valueVertex]
    · exfalso
      have hm := (hμ.2 (.inr (.inl j)))
      revert hv2 hm
      rcases μ (.inr (.inl j)) with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;>
        simp [REP_c1, REP_c2, valueVertex]
    · exfalso
      have hm := (hμ.2 (.inr (.inr (j, a))))
      revert hv2 hm
      rcases μ (.inr (.inr (j, a))) with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;>
        simp [REP_c1, REP_c2, valueVertex]
  have hScard : S.card ≤ 2 * B.card := by
    calc S.card ≤ _ := Finset.card_le_card hSB
      _ ≤ ∑ i ∈ B, ({valueVertex i 0, valueVertex i 1} : Finset (GadgetVertex m k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ B, 2 := Finset.sum_le_sum (fun i _ => Finset.card_le_two)
      _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hBcard : B.card ≤ gadgetMismatch A h b μ := by
    unfold gadgetMismatch
    rw [REP_edgeMismatch_eq]
    have hch : ∀ i ∈ B, ∃ s : Bit, ∀ t, μ (valueVertex i s) ≠ valueVertex (m := m) (ρ i) t := by
      intro i hi; rw [hBdef, Finset.mem_filter] at hi; exact hi.2
    choose! sf hsf using hch
    let e : Fin k → Sym2 (GadgetVertex m k) := fun i => s(variableAnchor i, valueVertex i (sf i))
    have hinj : Set.InjOn (fun i => Sym2.map μ (e i)) B := by
      intro i _ j _ hij
      have := Sym2.map.injective μ.injective hij
      simp only [e, Sym2.eq_iff] at this
      rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
      · simpa [variableAnchor] using h1
      · simp [variableAnchor, valueVertex] at h1
    calc B.card = (B.image (fun i => Sym2.map μ (e i))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        apply Finset.mem_union_left
        rw [Finset.mem_sdiff]
        constructor
        · exact Finset.mem_image.mpr ⟨e i, SimpleGraph.mem_edgeFinset.mpr (REP_spoke_adj A h 0 i (sf i)), rfl⟩
        · intro hx2
          rw [SimpleGraph.mem_edgeFinset] at hx2
          simp only [e, Sym2.map_mk, SimpleGraph.mem_edgeSet] at hx2
          rw [hρ] at hx2
          obtain ⟨t, ht⟩ := REP_anchor_adj A h b (ρ i) _ hx2
          exact hsf i hi t ht
  have hmod := edgeMismatch_le_of_eqOn (gadgetGraph A h 0) (gadgetGraph A h b) 13
    (REP_degBound A h 0) μ ν S hS
  refine ⟨ν, ⟨ρ, fun i => ⟨?_, fun s => ?_⟩⟩, ?_⟩
  · rw [hνμ (variableAnchor i)]
    · exact hρ i
    · rw [hρ i]; rfl
  · have hc := hνc (valueVertex i s)
    revert hc
    rcases ν (valueVertex i s) with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩)) <;>
      simp [REP_c1, REP_c2, valueVertex]
    intro hh
    rw [← hh, Equiv.apply_symm_apply]
  · unfold gadgetMismatch at hmod hBcard ⊢
    omega
