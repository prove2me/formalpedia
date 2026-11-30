-- Prove2me | solution 1 for AgnosticTNS.Aux.MON.tns_class_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:51:49.003031+00:00
-- url     : https://prove2.me/submissions/5b6209f8-8408-4301-91b4-1237980eef87

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi

namespace AgnosticTNS.Aux.MONpf
open AgnosticTNS

variable {n : ℕ} {G G' : SimpleGraph (Fin n)}

noncomputable def ext (G G' : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ) : G'.edgeSet → ℕ := by
  classical
  exact fun e => if h : e.1 ∈ G.edgeSet then w ⟨e.1, h⟩ else 1

lemma ext_pos (w : G.edgeSet → ℕ) (e : G'.edgeSet) (h : e.1 ∈ G.edgeSet) :
    ext G G' w e = w ⟨e.1, h⟩ := by
  classical
  unfold ext; rw [dif_pos h]

lemma ext_neg (w : G.edgeSet → ℕ) (e : G'.edgeSet) (h : e.1 ∉ G.edgeSet) :
    ext G G' w e = 1 := by
  classical
  unfold ext; rw [dif_neg h]

lemma mem_inc (hGG : G ≤ G') (v : Fin n) (e : G.incidenceSet v) : e.1 ∈ G'.incidenceSet v :=
  ⟨SimpleGraph.edgeSet_mono hGG e.2.1, e.2.2⟩

/-- the restriction map on global virtual index assignments -/
noncomputable def res (hGG : G ≤ G') (w : G.edgeSet → ℕ) (j : (e : G'.edgeSet) → Fin (ext G G' w e)) :
    (e : G.edgeSet) → Fin (w e) := fun e =>
  Fin.cast (ext_pos w ⟨e.1, SimpleGraph.edgeSet_mono hGG e.2⟩ e.2) (j ⟨e.1, SimpleGraph.edgeSet_mono hGG e.2⟩)

lemma res_bij (hGG : G ≤ G') (w : G.edgeSet → ℕ) : Function.Bijective (res hGG w) := by
  classical
  constructor
  · intro j1 j2 h
    funext e
    by_cases he : e.1 ∈ G.edgeSet
    · have := congrFun h ⟨e.1, he⟩
      simp only [res, Fin.ext_iff] at this
      exact Fin.ext this
    · have h1 := lt_of_lt_of_eq (j1 e).2 (ext_neg w e he)
      have h2 := lt_of_lt_of_eq (j2 e).2 (ext_neg w e he)
      exact Fin.ext (by omega)
  · intro j
    refine ⟨fun e => if he : e.1 ∈ G.edgeSet then Fin.cast (ext_pos w e he).symm (j ⟨e.1, he⟩)
      else ⟨0, by rw [ext_neg w e he]; omega⟩, ?_⟩
    funext e
    simp only [res]
    rw [dif_pos e.2]
    exact Fin.ext (by simp)

lemma tnState_eq {d : ℕ} (hGG : G ≤ G') (w : G.edgeSet → ℕ)
    (φ : (v : Fin n) → Fin d → ((e : G.incidenceSet v) →
      Fin (w ⟨e.1, G.incidenceSet_subset v e.2⟩)) → ℂ) :
    tnState G' (ext G G' w) (fun v i jl => φ v i (fun e =>
      Fin.cast (ext_pos w ⟨e.1, G'.incidenceSet_subset v (mem_inc hGG v e)⟩
        (G.incidenceSet_subset v e.2)) (jl ⟨e.1, mem_inc hGG v e⟩))) = tnState G w φ := by
  classical
  funext i
  unfold tnState
  exact Fintype.sum_bijective (res hGG w) (res_bij hGG w) _ _ (fun j => rfl)

end AgnosticTNS.Aux.MONpf

namespace AgnosticTNS.Aux.MONpf
open AgnosticTNS

theorem mono {n : ℕ} (d : ℕ) (G G' : SimpleGraph (Fin n)) (hGG : G ≤ G') (χ : ℕ) (hχ : 1 ≤ χ) :
    TNSchi d G χ ⊆ TNSchi d G' χ := by
  intro ψ hψ
  simp only [TNSchi, Set.mem_iUnion] at hψ ⊢
  obtain ⟨w, hw, ⟨φ, rfl⟩, hn⟩ := hψ
  refine ⟨ext G G' w, fun e => ?_, ⟨_, (tnState_eq hGG w φ).symm⟩, hn⟩
  by_cases he : e.1 ∈ G.edgeSet
  · rw [ext_pos w e he]; exact hw _
  · rw [ext_neg w e he]; exact ⟨le_rfl, hχ⟩

lemma path_le_cycle (n : ℕ) : SimpleGraph.pathGraph n ≤ SimpleGraph.cycleGraph n := by
  intro u v h
  rw [SimpleGraph.pathGraph_adj] at h
  rw [SimpleGraph.cycleGraph_adj']
  rcases h with h | h
  · right; rw [Fin.sub_val_of_le (by rw [Fin.le_iff_val_le_val]; omega)]; omega
  · left; rw [Fin.sub_val_of_le (by rw [Fin.le_iff_val_le_val]; omega)]; omega

end AgnosticTNS.Aux.MONpf

open AgnosticTNS AgnosticTNS.Aux.MONpf in
theorem solution (d χ : ℕ) (hχ : 1 ≤ χ) :
    (∀ (n : ℕ) (G G' : SimpleGraph (Fin n)), G ≤ G' → TNSchi d G χ ⊆ TNSchi d G' χ) ∧
    (∀ n : ℕ, TNSchi d (SimpleGraph.pathGraph n) χ ⊆ TNSchi d (SimpleGraph.cycleGraph n) χ) :=
  ⟨fun _ G G' h => mono d G G' h χ hχ, fun n => mono d _ _ (path_le_cycle n) χ hχ⟩
