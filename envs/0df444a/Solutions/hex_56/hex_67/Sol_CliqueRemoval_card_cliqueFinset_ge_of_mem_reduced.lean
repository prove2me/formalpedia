-- Prove2me | solution 1 for CliqueRemoval.card_cliqueFinset_ge_of_mem_reduced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:50:23.151621+00:00
-- url     : https://prove2.me/submissions/e2b2d322-ac91-4690-b661-d7231de39867

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Theorems.hex_72.hex_6e.Thm_CliqueRemoval_card_bound
public import Theorems.hex_7d.hex_72.Thm_CliqueCounting_card_cliqueFinset_ge


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}
namespace CliqueRemoval
theorem _root_.solution {r B : ℕ} {ε η d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hηd : 2 * r * η ≤ d ^ (r - 1)) (hdη : d + η ≤ ε / 4) (hP₁ : P.IsEquipartition)
    (hP₃ : #P.parts ≤ B) {t : Finset α}
    (ht : (G.regularityReduced P η (ε / 4)).IsNClique r t) :
    d ^ r.choose 2 / 2 ^ r * (card α / (2 * B : ℝ)) ^ r ≤ #(G.cliqueFinset r) := by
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
  have key : ∀ i j, i ≠ j → U i ∈ P.parts ∧ U j ∈ P.parts ∧ U i ≠ U j ∧
      G.IsUniform η (U i) (U j) ∧ ε / 4 ≤ G.edgeDensity (U i) (U j) := by
    intro i j hij
    obtain ⟨-, X, hX, Y, hY, hxX, hyY, hXY, hu, hdens⟩ := hv i j hij
    have h1 : U i = X := P.part_eq_of_mem hX hxX
    have h2 : U j = Y := P.part_eq_of_mem hY hyY
    rw [h1, h2]
    exact ⟨hX, hY, hXY, hu, hdens⟩
  have hcount := CliqueCounting.card_cliqueFinset_ge G U hη hd hηd
    (fun i j hij ↦ by
      obtain ⟨h1, h2, h3, -⟩ := key i j hij
      exact P.disjoint h1 h2 h3)
    (fun i j hij ↦ (key i j hij).2.2.2.1)
    (fun i j hij ↦ hdη.trans (key i j hij).2.2.2.2)
  refine le_trans ?_ hcount
  gcongr
  calc
    (card α / (2 * B : ℝ)) ^ r = ∏ _i : Fin r, (card α / (2 * B : ℝ)) := by
      rw [prod_const, card_univ, Fintype.card_fin]
    _ ≤ ∏ i, (#(U i) : ℝ) := by
      gcongr with i
      exact card_bound hP₁ hP₃ (P.part_mem.2 (mem_univ _))
end CliqueRemoval
