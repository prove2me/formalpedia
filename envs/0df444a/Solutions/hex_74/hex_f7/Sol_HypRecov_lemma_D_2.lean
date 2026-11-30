-- Prove2me | solution 1 for HypRecov.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:28:27.657202+00:00
-- url     : https://prove2.me/submissions/26a06a20-2e0f-46d3-9791-1827a3abbe39

import Mathlib
import Definitions.hex_44.hex_d8.Def_HypRecov_incident

open HypRecov

namespace HypRecov.FD

/-- Core of Lemma D.2: every `G`-edge crossing `S` is a `C`-edge, provided `b_C(S) < h`. -/
theorem crossing_adj {n : ℕ} (G C : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (h : ℕ) (hpaths : ∀ u v : Fin n, G.Adj u v → ¬ C.Adj u v → IntDisjointPaths C u v h)
    (S : Finset (Fin n)) (hb : (incident C S).card < h)
    (u v : Fin n) (huv : G.Adj u v) (hu : u ∈ S) (hv : v ∉ S) : C.Adj u v := by
  by_contra hC
  obtain ⟨p, _hp, hdisj⟩ := hpaths u v huv hC
  have key : ∀ i : Fin h, ∃ w, w ∈ incident C S ∧ w ∈ (p i).support ∧ w ≠ u ∧ w ≠ v := by
    intro i
    obtain ⟨d, hd, hd1, hd2⟩ := (p i).exists_boundary_dart (S : Set (Fin n)) hu hv
    have hadj : C.Adj d.fst d.snd := d.adj
    have hfst : d.fst ∈ incident C S := by
      simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d.snd, hadj, by simp_all⟩
    have hsnd : d.snd ∈ incident C S := by
      simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d.fst, hadj.symm, by simp_all⟩
    have h1 : d.fst ≠ v := fun e => hv (e ▸ hd1)
    have h2 : d.snd ≠ u := fun e => hd2 (e ▸ hu)
    by_cases hfu : d.fst = u
    · refine ⟨d.snd, hsnd, (p i).dart_snd_mem_support_of_mem_darts hd, h2, ?_⟩
      intro hsv
      apply hC
      have := hadj
      rw [hfu, hsv] at this
      exact this
    · exact ⟨d.fst, hfst, (p i).dart_fst_mem_support_of_mem_darts hd, hfu, h1⟩
  choose w hwI hws hwu hwv using key
  have hinj : Function.Injective w := by
    intro i j hij
    by_contra hne
    rcases hdisj i j hne (w i) (hws i) (hij ▸ hws j) with e | e
    · exact hwu i e
    · exact hwv i e
  have : Fintype.card (Fin h) ≤ (incident C S).card := by
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin h))) w
      (fun i _ => hwI i) (fun i _ j _ e => hinj e)
    simpa using this
  simp at this
  omega

end HypRecov.FD

theorem solution {n : ℕ} (G C : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (hCG : C ≤ G) (h : ℕ)
    (hpaths : ∀ u v : Fin n, G.Adj u v → ¬ C.Adj u v → IntDisjointPaths C u v h)
    (S : Finset (Fin n)) (hb : (incident C S).card < h) :
    crossEdges C S = crossEdges G S ∧ (incident C S).card = (incident G S).card := by
  have key := HypRecov.FD.crossing_adj G C h hpaths S hb
  have hI : incident C S = incident G S := by
    ext x
    simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hxy, hs⟩
      exact ⟨y, hCG hxy, hs⟩
    · rintro ⟨y, hxy, hs⟩
      refine ⟨y, ?_, hs⟩
      by_cases hx : x ∈ S
      · exact key x y hxy hx (hs.mp hx)
      · have hy : y ∈ S := by tauto
        exact (key y x hxy.symm hy hx).symm
  refine ⟨?_, by rw [hI]⟩
  ext e
  simp only [crossEdges, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, rest⟩
    exact ⟨SimpleGraph.edgeSet_mono hCG he, rest⟩
  · rintro ⟨he, a, b, rfl, ha, hb'⟩
    exact ⟨key a b he ha hb', a, b, rfl, ha, hb'⟩
