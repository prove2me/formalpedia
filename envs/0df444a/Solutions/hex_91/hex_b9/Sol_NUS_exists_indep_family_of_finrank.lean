-- Prove2me | solution 1 for NUS.exists_indep_family_of_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:16:31.081189+00:00
-- url     : https://prove2.me/submissions/6c4c06e5-9f32-45ab-b2c1-3a0265fd29a7

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_ec.hex_2f.Thm_NUS_NearUni_comp

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
theorem _root_.solution {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ι : Type*} (g : ι → V) (d : ℕ)
    (hd : d ≤ Module.finrank F (Submodule.span F (Set.range g))) :
    ∃ t : Fin d → ι, LinearIndependent F (fun j => g (t j)) := by
  classical
  obtain ⟨sb, hsub, hspan, hli⟩ := exists_linearIndependent F (Set.range g)
  have hfin : sb.Finite := hli.setFinite
  haveI := hfin.fintype
  have hcard : d ≤ Fintype.card sb := by
    have h1 : Module.finrank F (Submodule.span F sb) = sb.toFinset.card :=
      finrank_span_set_eq_card hli
    rw [hspan] at h1
    rw [Set.toFinset_card] at h1
    omega
  let emb : Fin d ↪ sb :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin sb).symm.toEmbedding
  have hsel : ∀ x : sb, ∃ i : ι, g i = (x : V) := fun x => hsub x.2
  choose sel hsel using hsel
  refine ⟨fun j => sel (emb j), ?_⟩
  have hfun : (fun j => g (sel (emb j))) = (fun x : sb => (x : V)) ∘ emb := by
    funext j
    simp [hsel]
  rw [hfun]
  exact hli.comp emb emb.injective
end NUS
