-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_affineCover_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:11.407996+00:00
-- url     : https://prove2.me/submissions/351d181b-edbe-4fe2-aede-e6aa2ba23cc9

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
variable {X : Scheme.{u}}
variable {M M' L : X.Modules} {U V : X.Opens} {s : ((preMod X).obj L).obj (op U)}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hL : IsInvertibleSheaf L) :
    ∃ (V : X → X.Opens) (s : ∀ x, ((preMod X).obj L).obj (op (V x))),
      (∀ x, IsAffineOpen (V x)) ∧ (∀ x, x ∈ V x) ∧
        ∀ x, IsBasisOn ((preMod X).obj L) (V x) (s x) := by
  have key : ∀ x : X, ∃ (W : X.Opens) (t : ((preMod X).obj L).obj (op W)),
      IsAffineOpen W ∧ x ∈ W ∧ IsBasisOn ((preMod X).obj L) W t := by
    intro x
    obtain ⟨U, hxU, t, ht⟩ := hL x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (U : Set X) from hxU) U.2
    exact ⟨W, resM _ hWU t, hW, hxW, ht.restrict hWU⟩
  choose V s hV hx hs using key
  exact ⟨V, s, hV, hx, hs⟩
end GroundTheory.Arith.SchemeCoh
