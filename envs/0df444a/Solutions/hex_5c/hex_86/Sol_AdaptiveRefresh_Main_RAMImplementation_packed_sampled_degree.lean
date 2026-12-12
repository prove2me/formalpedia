-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.packed_sampled_degree
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:47:22.760296+00:00
-- url     : https://prove2.me/submissions/769cfff4-a360-4984-88c5-19e9a7270776

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem pairWeights_sum_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).map Edge.weight).sum := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then e.weight else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv⟩
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then e.weight else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then e.weight else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

private theorem degree_eq_incident_weight (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v) (u : Fin n) :
    degree n L u = ((incident L u.val).map Edge.weight).sum := by
  exact pairWeights_sum_eq_incident_weight n L hL u

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem sampledGraph_readOutput {b : SampledBases} {G : Graph} {H : List ℕ} {halves : ℕ → List ℕ}
    {w : ℕ → ℝ} {s : ArithmeticState} (hinv : SampledGraphInv b G H halves w s.nm s.rm) :
    readOutput s = H.map fun idx =>
      let e := G.getD idx ⟨0, 0, 0, 0⟩
      ⟨e.id, e.u, e.v, w idx⟩ := by
  unfold readOutput
  refine List.ext_getElem ?_ ?_
  · simp [hinv.len_eq]
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range, hinv.len_eq] at hk1
    have ho := hinv.out_edge k hk1
    have hmem : H[k] < G.length := hinv.memG _ (List.getElem_mem hk1)
    have hgd : G.getD H[k] ⟨0, 0, 0, 0⟩ = G[H[k]] := by
      simp [List.getD_eq_getElem?_getD, hmem]
    simp only [List.getElem_map, List.getElem_range, hgd]
    rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- One half-edge of each sampled incident edge belongs to a fixed vertex,
including when several edge IDs have the same two endpoints. -/
theorem _root_.solution (b : SampledBases) (G : Graph) (H : List ℕ)
    (halves : ℕ → List ℕ) (w : ℕ → ℝ) (s : ArithmeticState) (u : Fin b.n) (weight : ℝ)
    (inv : SampledGraphInv b G H halves w s.nm s.rm) (hw : ∀ i ∈ H, w i = weight) :
    degree b.n (readOutput s) u = (s.nm (b.degHBase+u.val) : ℝ)*weight := by
  classical
  let e := fun i => G.getD i ⟨0,0,0,0⟩
  let keep := fun i => decide ((e i).u = u.val ∨ (e i).v = u.val)
  let half := fun i => if (e i).u = u.val then 2*i+1 else 2*i+2
  let xs := H.filter keep
  have atIdx (j) (hj : j ∈ H) : e j = G[j]'(inv.memG j hj) := by
    simp [e,List.getD_eq_getElem?_getD,inv.memG j hj]
  have valid (j) (hj : j ∈ H) : (e j).u < b.n ∧ (e j).v < b.n ∧ (e j).u ≠ (e j).v := by
    have hv := inv.validG.2 _ (List.getElem_mem (inv.memG j hj))
    rw [atIdx j hj]; exact ⟨hv.1,hv.2.1,hv.2.2.1⟩
  have nd : (xs.map half).Nodup := by
    apply (List.nodup_map_iff_inj_on (inv.nodupH.filter keep)).mpr
    intro i _ j _ he
    dsimp [half] at he
    split at he <;> split at he <;> omega
  have memb (h) : h ∈ xs.map half ↔ validHalfFor G H u.val h := by
    constructor
    · intro hh
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
      obtain ⟨hin,hy⟩ := List.mem_filter.mp hj
      refine ⟨j,hin,inv.memG _ hin,?_⟩
      rw [←atIdx j hin]
      change decide (_ ∨ _) = true at hy
      by_cases hu : (e j).u = u.val
      · exact Or.inl ⟨if_pos hu,hu⟩
      · exact Or.inr ⟨if_neg hu,(of_decide_eq_true hy).resolve_left hu⟩
    · rintro ⟨j,hj,_,he⟩
      rw [←atIdx j hj] at he
      apply List.mem_map.mpr
      refine ⟨j,List.mem_filter.mpr ⟨hj,?_⟩,?_⟩
      · change decide (_ ∨ _) = true
        exact decide_eq_true (he.elim (fun a => Or.inl a.2) (fun a => Or.inr a.2))
      · rcases he with ⟨rfl,hu⟩ | ⟨rfl,hv⟩
        · exact if_pos hu
        · exact if_neg (fun hu => (valid j hj).2.2 (hu.trans hv.symm))
  have perm := (List.perm_ext_iff_of_nodup (inv.half_inv u.val u.isLt).nodup nd).mpr
    (fun h => (inv.half_spec u.val u.isLt h).trans (memb h).symm)
  have len : (halves u.val).length = xs.length := by simpa using perm.length_eq
  let edge := fun i => {(e i) with weight := w i}
  have out : readOutput s = H.map edge := sampledGraph_readOutput inv
  have ends : ∀ a ∈ H.map edge, a.u < b.n ∧ a.v < b.n ∧ a.u ≠ a.v := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact valid i hi
  rw [out,degree_eq_incident_weight _ _ ends,inv.deg_eq _ u.isLt,len]
  have select : incident (H.map edge) u.val = xs.map edge := by
    simp [incident,List.filter_map,xs,keep,edge,Function.comp_def]
  rw [select,List.map_map]
  have const : xs.map (Edge.weight ∘ edge) = xs.map (fun _ => weight) := by
    apply List.map_congr_left
    intro i hi
    exact hw i (List.mem_filter.mp hi).1
  rw [const]
  simp

end AdaptiveRefresh.Main.RAMImplementation

end


