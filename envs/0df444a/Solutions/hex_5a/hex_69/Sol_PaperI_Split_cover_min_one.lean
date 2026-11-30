-- Prove2me | solution 1 for PaperI.Split.cover_min_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:55:45.448301+00:00
-- url     : https://prove2.me/submissions/9fa66945-6eed-4765-9d1c-a7dd0855d230

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution {x : CliqueEdge G → ℝ} (hx0 : ∀ e, 0 ≤ x e)
    (hcov : ∀ t : CliqueTri G,
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)), x e)
    (t : CliqueTri G) :
    1 ≤ ∑ e ∈ Finset.univ.filter (fun e => edgeMem G (Sum.inl e) (Sum.inl t)),
        min (x e) 1 := by
  by_cases h : ∃ e ∈ Finset.univ.filter ( fun e => G.edgeMem ( Sum.inl e ) ( Sum.inl t ) ), 1 ≤ x e;
  · obtain ⟨ e, he₁, he₂ ⟩ := h;
    exact le_trans ( by aesop ) ( Finset.single_le_sum ( fun a _ => le_min ( hx0 a ) zero_le_one ) he₁ );
  · exact hcov t |> le_trans <| Finset.sum_le_sum fun e he => by rw [ min_eq_left ] ; exact le_of_not_ge fun he' => h ⟨ e, he, he' ⟩ ;
end PaperI.Split
