-- Prove2me | solution 1 for TuranStability.ErdosSimonovits.regularityReduced_cliqueFree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:06:46.598189+00:00
-- url     : https://prove2.me/submissions/2a13a704-b15c-44b7-ba6e-0406fd5ae0db

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Definitions.hex_bc.hex_ba.Def_TuranStability_Embedding
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Theorems.hex_6d.hex_96.Thm_TuranStability_CliqueRemoval_card_bound
public import Theorems.hex_77.hex_23.Thm_TuranStability_Embedding_isContained_of_isUniform


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits
namespace ErdosSimonovits
theorem _root_.solution {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {β : Type*} [Fintype β] (L : SimpleGraph β)
    {r : ℕ} (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y)
    {P : Finpartition (univ : Finset α)} {B : ℕ} {η d ε : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hd₁ : d ≤ 1) (hηd : 2 * card β * η ≤ d ^ card β) (hdη : d + η ≤ ε / 4)
    (hP₁ : P.IsEquipartition) (hP₃ : #P.parts ≤ B)
    (hsize : 2 * card β ≤ d ^ card β * (card α / (2 * B : ℝ))) (hL : ¬ L.IsContained G) :
    (G.regularityReduced P η (ε / 4)).CliqueFree r := by
  intro t ht
  let e := t.equivFin
  let v : Fin r → α := fun i ↦ (e.symm (Fin.cast ht.card_eq.symm i) : α)
  have hv : ∀ i j, i ≠ j → (G.regularityReduced P η (ε / 4)).Adj (v i) (v j) := by
    intro i j hij
    refine ht.isClique (e.symm _).2 (e.symm _).2 ?_
    intro h
    apply hij
    have := e.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  let U : Fin r → Finset α := fun i ↦ P.part (v i)
  have key : ∀ i j, i ≠ j → G.IsUniform η (U i) (U j) ∧ ε / 4 ≤ G.edgeDensity (U i) (U j) := by
    intro i j hij
    obtain ⟨-, X, hX, Y, hY, hxX, hyY, -, hu, hdens⟩ := hv i j hij
    have h1 : U i = X := P.part_eq_of_mem hX hxX
    have h2 : U j = Y := P.part_eq_of_mem hY hyY
    rw [h1, h2]
    exact ⟨hu, hdens⟩
  refine hL (Embedding.isContained_of_isUniform G L c hc U hη hd hd₁ hηd (fun i ↦ ?_)
    (fun i j hij ↦ (key i j hij).1) (fun i j hij ↦ hdη.trans (key i j hij).2))
  refine hsize.trans ?_
  gcongr
  exact CliqueRemoval.card_bound hP₁ hP₃ (P.part_mem.2 (mem_univ _))
end ErdosSimonovits
