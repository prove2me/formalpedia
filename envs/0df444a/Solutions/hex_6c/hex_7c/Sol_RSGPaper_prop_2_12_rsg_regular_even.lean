-- Prove2me | solution 1 for RSGPaper.prop_2_12_rsg_regular_even
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T00:48:07.224211+00:00
-- url     : https://prove2.me/submissions/11820732-5ae7-4ac2-8e7a-208d9080c3e8

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Theorems.hex_97.hex_80.Thm_RSGPaper_prop_2_2_vig_even_degree
import Theorems.hex_95.hex_62.Thm_RSGPaper_prop_2_7_eig_vertex_transitive
import Mathlib.Data.Set.Card

open RSGRecognition

namespace RSGPaper.Prop212

/-- An automorphism carries `N(u)` onto `N(f u)`, so degrees are preserved. -/
lemma ncard_neighborSet_map {V : Type} (G : SimpleGraph V) (f : GraphAut G) (u : V) :
    (G.neighborSet (f.val u)).ncard = (G.neighborSet u).ncard := by
  have himg : f.val '' G.neighborSet u = G.neighborSet (f.val u) := by
    ext y
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (f.property u x).mpr hx
    · intro hy
      refine ⟨f.val.symm y, ?_, by simp⟩
      have h := f.property u (f.val.symm y)
      simp only [Equiv.apply_symm_apply] at h
      exact h.mp hy
  rw [← himg, Set.ncard_image_of_injective _ f.val.injective]

end RSGPaper.Prop212

open RSGPaper RSGPaper.Prop212 in
theorem solution {V : Type} [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (hconn : G.Connected) (hG : IsRSG G) :
    ∃ k : ℕ, 0 < k ∧ Even k ∧ ∀ v : V, (G.neighborSet v).ncard = k := by
  obtain ⟨σ, hvalid, -⟩ := hG
  have hVIG : IsVIG G := fun v => ⟨σ (.inl v), hvalid _⟩
  have hEIG : IsEIG G := fun e => ⟨σ (.inr e), hvalid _⟩
  have hVT := prop_2_7_eig_vertex_transitive G hconn hEIG
  have heven := (prop_2_2_vig_even_degree G hVIG).1
  obtain ⟨v₀, w, hne⟩ := exists_pair_ne V
  have hreg : ∀ v, (G.neighborSet v).ncard = (G.neighborSet v₀).ncard := by
    intro v
    obtain ⟨f, hf⟩ := hVT v₀ v
    rw [← hf, ncard_neighborSet_map]
  refine ⟨(G.neighborSet v₀).ncard, ?_, heven v₀, hreg⟩
  obtain ⟨p⟩ := hconn.preconnected v₀ w
  cases p with
  | nil => exact absurd rfl hne
  | cons h _ => exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, h⟩
