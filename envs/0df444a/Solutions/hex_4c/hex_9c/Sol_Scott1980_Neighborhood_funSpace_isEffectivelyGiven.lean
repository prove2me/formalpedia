-- Prove2me | solution 1 for Scott1980.Neighborhood.funSpace_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:12.704477+00:00
-- url     : https://prove2.me/submissions/1ab9f6b2-33d3-496f-a144-e326c3f0fccc

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_a6.hex_23.Thm_Scott1980_Neighborhood_funConsChar_spec
import Theorems.hex_e2.hex_ea.Thm_Scott1980_Neighborhood_primrec_funConsChar
import Theorems.hex_4c.hex_91.Thm_Scott1980_Neighborhood_ComputablePresentation_eq_computable
import Theorems.hex_b1.hex_0f.Thm_Scott1980_Neighborhood_ComputablePresentation_incl_computable
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution (h₀ : V₀.IsEffectivelyGiven) (h₁ : V₁.IsEffectivelyGiven) :
    (funSpace V₀ V₁).IsEffectivelyGiven := by
  obtain ⟨P₀⟩ := h₀
  obtain ⟨P₁⟩ := h₁
  obtain ⟨incl0, hincl0p, hincl0s⟩ := P₀.incl_computable
  obtain ⟨incl1, hincl1p, hincl1s⟩ := P₁.incl_computable
  obtain ⟨eq1, heq1p, heq1s⟩ := P₁.eq_computable
  obtain ⟨fc0, hfc0p, hfc0s⟩ := P₀.cons_computable
  obtain ⟨fc1, hfc1p, hfc1s⟩ := P₁.cons_computable
  exact ⟨funPresentation P₀ P₁ (funConsChar P₀ P₁ fc0 fc1) incl0 incl1 eq1
    (funConsChar_spec P₀ P₁ fc0 fc1 (fun s => (hfc0s s).symm) (fun s => (hfc1s s).symm))
    (primrec_funConsChar P₀ P₁ fc0 fc1 hfc0p hfc1p)
    (fun s => (hincl0s s).symm) hincl0p
    (fun s => (hincl1s s).symm) hincl1p
    (fun s => (heq1s s).symm) heq1p⟩
end Scott1980.Neighborhood
