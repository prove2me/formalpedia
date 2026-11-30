-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.residual_flow_cut_answer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:18:46.290819+00:00
-- url     : https://prove2.me/submissions/bec8e95d-66a7-495c-907b-4ad815c27228

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTResArc

lemma div_sum_arcs (G : Network) (flow : ℕ → ℝ) (A : Finset ℕ) :
    (A.sum fun v => divergence G flow v) =
      ∑ i : Fin G.arcs.length, ((if G.incidence.tail i ∈ A then flow i else 0) -
        (if G.incidence.head i ∈ A then flow i else 0)) := by
  unfold divergence
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]

lemma cut_fin (G : Network) (A X : Finset ℕ) :
    weight G A X = ∑ i : Fin G.arcs.length,
      (if (G.arcs.get i).tail ∈ A ∧ (G.arcs.get i).head ∈ X then (G.arcs.get i).capacity else 0) := by
  unfold weight
  rw [← Fin.sum_univ_fun_getElem]
  rfl

end CCTResArc

open CCTResArc in
theorem solution (G : Network) (hV : G.Valid) (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices)
    (hst : s ≠ t) (flow : ℕ → ℝ)
    (hb : ∀ i < G.arcs.length, 0 ≤ flow i ∧ flow i ≤ G.arcs[i]!.capacity)
    (hc : ∀ v ∈ G.vertices, v ≠ s → v ≠ t → divergence G flow v = 0)
    -- the flow is maximum: its value is attained by some s-t cut
    (hmax : ∃ X, PairSide G s t X ∧ divergence G flow s = cut G X) :
    -- the vertices not reachable from s along residual arcs form the sink side of a
    -- flow-cut answer, which is a minimum s-t cut
    ∃ Z : Finset ℕ,
      (∀ v, v ∈ Z ↔ v ∈ G.vertices ∧ ¬ Relation.ReflTransGen
        (fun u w => ∃ i : Fin G.arcs.length,
          (G.incidence.tail i = u ∧ G.incidence.head i = w ∧ flow i < (G.arcs.get i).capacity) ∨
          (G.incidence.tail i = w ∧ G.incidence.head i = u ∧ 0 < flow i)) s v) ∧
      FlowCutAnswer G s t flow Z ∧ OptimalPair G s t Z := by
  classical
  set V := G.vertices with hVdef
  set m := G.arcs.length
  set a : Fin m → Arc := fun i => G.arcs.get i with ha
  have hcap : ∀ i : Fin m, G.arcs[(i : ℕ)]! = a i := by
    intro i; simp only [a, getElem!_def, List.getElem?_eq_getElem i.2]; rfl
  have hb' : ∀ i : Fin m, 0 ≤ flow i ∧ flow i ≤ (a i).capacity := by
    intro i; rw [← hcap i]; exact hb i i.2
  have hend : ∀ i : Fin m, (a i).tail ∈ V ∧ (a i).head ∈ V := by
    intro i; exact ⟨(hV _ (List.get_mem _ _)).1, (hV _ (List.get_mem _ _)).2.1⟩
  -- net flow out of the source side A = V \ X
  have outA : ∀ X : Finset ℕ, X ⊆ V → s ∉ X → t ∈ X →
      divergence G flow s =
        (∑ i : Fin m, if (a i).tail ∈ V \ X ∧ (a i).head ∈ X then flow i else 0) -
        (∑ i : Fin m, if (a i).tail ∈ X ∧ (a i).head ∈ V \ X then flow i else 0) := by
    intro X hXV hsX htX
    have h1 : ((V \ X).sum fun v => divergence G flow v) = divergence G flow s := by
      rw [sum_eq_single s]
      · intro v hv hvs
        obtain ⟨hvV, hvX⟩ := mem_sdiff.mp hv
        exact hc v hvV hvs (fun h => hvX (h ▸ htX))
      · intro h; exact absurd (mem_sdiff.mpr ⟨hs, hsX⟩) h
    rw [← h1, div_sum_arcs, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    obtain ⟨h1, h2⟩ := hend i
    show ((if (a i).tail ∈ V \ X then flow i else 0) - (if (a i).head ∈ V \ X then flow i else 0)) = _
    simp only [mem_sdiff]
    by_cases ht' : (a i).tail ∈ X <;> by_cases hh : (a i).head ∈ X <;> simp [ht', hh, h1, h2]
  have cutA : ∀ X : Finset ℕ, cut G X =
      ∑ i : Fin m, if (a i).tail ∈ V \ X ∧ (a i).head ∈ X then (a i).capacity else 0 :=
    fun X => cut_fin G _ _
  -- weak duality
  have weak : ∀ Y, PairSide G s t Y → divergence G flow s ≤ cut G Y := by
    rintro Y ⟨⟨hYV, -, hsY⟩, htY⟩
    rw [outA Y hYV hsY htY, cutA Y]
    have hP : (∑ i : Fin m, if (a i).tail ∈ V \ Y ∧ (a i).head ∈ Y then flow i else 0) ≤
        ∑ i : Fin m, if (a i).tail ∈ V \ Y ∧ (a i).head ∈ Y then (a i).capacity else 0 := by
      apply sum_le_sum; intro i _; split_ifs
      · exact (hb' i).2
      · exact le_refl 0
    have hQ : 0 ≤ ∑ i : Fin m, if (a i).tail ∈ Y ∧ (a i).head ∈ V \ Y then flow i else 0 := by
      apply sum_nonneg; intro i _; split_ifs
      · exact (hb' i).1
      · exact le_refl 0
    linarith
  -- saturation of the given maximum cut
  obtain ⟨X, ⟨⟨hXV, -, hsX⟩, htX⟩, hXval⟩ := hmax
  have hsat : ∀ i : Fin m, ((a i).tail ∈ V \ X → (a i).head ∈ X → flow i = (a i).capacity) ∧
      ((a i).tail ∈ X → (a i).head ∈ V \ X → flow i = 0) := by
    have h := outA X hXV hsX htX
    rw [hXval, cutA X] at h
    have hP0 : (∑ i : Fin m, ((if (a i).tail ∈ V \ X ∧ (a i).head ∈ X then (a i).capacity else 0) -
        (if (a i).tail ∈ V \ X ∧ (a i).head ∈ X then flow i else 0))) = 0 ∧
        (∑ i : Fin m, if (a i).tail ∈ X ∧ (a i).head ∈ V \ X then flow i else 0) = 0 := by
      have hA0 : 0 ≤ ∑ i : Fin m, ((if (a i).tail ∈ V \ X ∧ (a i).head ∈ X then (a i).capacity else 0) -
          (if (a i).tail ∈ V \ X ∧ (a i).head ∈ X then flow i else 0)) := by
        apply sum_nonneg; intro i _; split_ifs
        · linarith [(hb' i).2]
        · simp
      have hB0 : 0 ≤ ∑ i : Fin m, if (a i).tail ∈ X ∧ (a i).head ∈ V \ X then flow i else 0 := by
        apply sum_nonneg; intro i _; split_ifs
        · exact (hb' i).1
        · exact le_refl 0
      rw [sum_sub_distrib] at hA0 ⊢
      constructor <;> linarith
    intro i
    constructor
    · intro h1 h2
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => by
        show (0 : ℝ) ≤ ((if (a j).tail ∈ V \ X ∧ (a j).head ∈ X then (a j).capacity else 0) -
          (if (a j).tail ∈ V \ X ∧ (a j).head ∈ X then flow j else 0))
        split_ifs
        · linarith [(hb' j).2]
        · simp)).mp hP0.1 i (mem_univ _)
      rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩] at this
      linarith
    · intro h1 h2
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => by
        show (0 : ℝ) ≤ (if (a j).tail ∈ X ∧ (a j).head ∈ V \ X then flow j else 0)
        split_ifs
        · exact (hb' j).1
        · exact le_refl 0)).mp hP0.2 i (mem_univ _)
      rwa [if_pos ⟨h1, h2⟩] at this
  set step : ℕ → ℕ → Prop := fun u w => ∃ i : Fin G.arcs.length,
    (G.incidence.tail i = u ∧ G.incidence.head i = w ∧ flow i < (G.arcs.get i).capacity) ∨
    (G.incidence.tail i = w ∧ G.incidence.head i = u ∧ 0 < flow i) with hstep
  have hreachX : ∀ v, Relation.ReflTransGen step s v → v ∉ X := by
    intro v hv
    induction hv with
    | refl => exact hsX
    | tail _ hst' ih =>
      rename_i u w _
      obtain ⟨i, h | h⟩ := hst'
      · obtain ⟨htl, hhd, hlt⟩ := h
        intro hwX
        have htl' : (a i).tail = u := htl
        have hhd' : (a i).head = w := hhd
        have huV : u ∈ V := htl' ▸ (hend i).1
        have := (hsat i).1 (by rw [htl']; exact mem_sdiff.mpr ⟨huV, ih⟩) (by rw [hhd']; exact hwX)
        have hlt' : flow i < (a i).capacity := hlt
        linarith
      · obtain ⟨htl, hhd, hpos⟩ := h
        intro hwX
        have htl' : (a i).tail = w := htl
        have hhd' : (a i).head = u := hhd
        have huV : u ∈ V := hhd' ▸ (hend i).2
        have := (hsat i).2 (by rw [htl']; exact hwX) (by rw [hhd']; exact mem_sdiff.mpr ⟨huV, ih⟩)
        linarith
  have htR : ¬ Relation.ReflTransGen step s t := fun h => hreachX t h htX
  let Z := V.filter fun v => ¬ Relation.ReflTransGen step s v
  have hZV : Z ⊆ V := filter_subset _ _
  have htZ : t ∈ Z := mem_filter.mpr ⟨ht, htR⟩
  have hsZ : s ∉ Z := fun h => (mem_filter.mp h).2 Relation.ReflTransGen.refl
  have hside : PairSide G s t Z := ⟨⟨hZV, ⟨t, htZ⟩, hsZ⟩, htZ⟩
  have hR : ∀ u ∈ V \ Z, Relation.ReflTransGen step s u := by
    intro u hu
    obtain ⟨huV, huZ⟩ := mem_sdiff.mp hu
    by_contra hn
    exact huZ (mem_filter.mpr ⟨huV, hn⟩)
  have hcutZ : divergence G flow s = cut G Z := by
    rw [outA Z hZV hsZ htZ, cutA Z]
    have hQ : (∑ i : Fin m, if (a i).tail ∈ Z ∧ (a i).head ∈ V \ Z then flow i else 0) = 0 := by
      apply sum_eq_zero; intro i _
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        by_contra hne
        have hpos : 0 < flow i := lt_of_le_of_ne (hb' i).1 (Ne.symm hne)
        exact (mem_filter.mp h1).2 ((hR _ h2).tail ⟨i, Or.inr ⟨rfl, rfl, hpos⟩⟩)
      · rfl
    have hP : (∑ i : Fin m, if (a i).tail ∈ V \ Z ∧ (a i).head ∈ Z then flow i else 0) =
        ∑ i : Fin m, if (a i).tail ∈ V \ Z ∧ (a i).head ∈ Z then (a i).capacity else 0 := by
      apply sum_congr rfl; intro i _
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        by_contra hne
        have hlt : flow i < (a i).capacity := lt_of_le_of_ne (hb' i).2 hne
        exact (mem_filter.mp h2).2 ((hR _ h1).tail ⟨i, Or.inl ⟨rfl, rfl, hlt⟩⟩)
      · rfl
    rw [hQ, hP, sub_zero]
  refine ⟨Z, fun v => ?_, ⟨hV, hs, ht, hst, hside, hb, hc, hcutZ⟩,
    ⟨hside, fun Y hY => hcutZ ▸ weak Y hY⟩⟩
  simp only [Z, mem_filter, step]
