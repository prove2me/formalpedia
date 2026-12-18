-- Prove2me | solution 1 for ProperEqExtensive.Poly.twoPerPath_not_polymatrix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:32:20.721578+00:00
-- url     : https://prove2.me/submissions/33383f0f-ef04-4c4a-a3dd-d2252d841886

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive
namespace NPC

abbrev binT : TFDP where
  m := 3
  k := 1
  root := 0
  parent := fun _ => 0
  dec := fun σ => if σ = 0 then none else some 0
  dec_eq_none_iff := by decide
  actions_nonempty := fun j => ⟨1, by fin_cases j; decide⟩
  depth := fun σ => if σ = 0 then 0 else 1
  depth_lt := by decide

abbrev game : EFG where
  n := 3
  T := fun _ => binT
  terms := [⟨![0, 0, 1], fun i => if i = 2 then (0 : Fin 3) else 1⟩]

def pa : Fin 3 → ℝ := ![1, 1, 0]
def pb : Fin 3 → ℝ := ![1, 0, 1]

theorem pa_mem : pa ∈ binT.seqPoly := by
  refine ⟨by simp [pa], ?_, ?_⟩
  · intro j
    fin_cases j
    simp only [TFDP.acts]
    rw [Finset.sum_filter, Fin.sum_univ_three]
    simp [pa]
  · intro σ; fin_cases σ <;> simp [pa]

theorem pb_mem : pb ∈ binT.seqPoly := by
  refine ⟨by simp [pb], ?_, ?_⟩
  · intro j
    fin_cases j
    simp only [TFDP.acts]
    rw [Finset.sum_filter, Fin.sum_univ_three]
    simp [pb]
  · intro σ; fin_cases σ <;> simp [pb]

def prof (a b : Fin 3 → ℝ) : game.Profile := fun j => if j = 0 then a else if j = 1 then b else pa

theorem prof_mem (a b : Fin 3 → ℝ) (ha : a ∈ binT.seqPoly) (hb : b ∈ binT.seqPoly) :
    ∀ j, prof a b j ∈ (game.T j).seqPoly := by
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact pa_mem

theorem npc_paths : ∀ t ∈ game.terms,
    (Finset.univ.filter (fun j => t.seq j ≠ (game.T j).root)).card ≤ 2 := by
  intro t ht
  simp only [game, List.mem_singleton] at ht
  subst ht
  decide

theorem npc_not : ¬ game.IsPolymatrix := by
  intro hpoly
  obtain ⟨A, hA⟩ := hpoly 2
  have e1 := hA (prof pa pa) (prof_mem _ _ pa_mem pa_mem)
  have e2 := hA (prof pa pb) (prof_mem _ _ pa_mem pb_mem)
  have e3 := hA (prof pb pa) (prof_mem _ _ pb_mem pa_mem)
  have e4 := hA (prof pb pb) (prof_mem _ _ pb_mem pb_mem)
  have herase : (Finset.univ.erase (2 : Fin game.n)) = {0, 1} := by decide
  rw [herase] at e1 e2 e3 e4
  simp [EFG.U, game, prof, pa, pb, Fin.sum_univ_three, Fin.prod_univ_three] at e1 e2 e3 e4
  linarith

theorem npc_main : ∃ Γ : EFG, (∀ t ∈ Γ.terms,
    (Finset.univ.filter (fun j => t.seq j ≠ (Γ.T j).root)).card ≤ 2) ∧ ¬ Γ.IsPolymatrix :=
  ⟨game, npc_paths, npc_not⟩

end NPC
end ProperEqExtensive

open ProperEqExtensive in
theorem solution : ∃ Γ : EFG, (∀ t ∈ Γ.terms, (Finset.univ.filter (fun j => t.seq j ≠ (Γ.T j).root)).card ≤ 2) ∧ ¬ Γ.IsPolymatrix :=
  ProperEqExtensive.NPC.npc_main
