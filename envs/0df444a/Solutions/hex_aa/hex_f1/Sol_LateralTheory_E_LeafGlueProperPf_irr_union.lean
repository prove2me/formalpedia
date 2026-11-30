-- Prove2me | solution 1 for LateralTheory.E.LeafGlueProperPf.irr_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:14:17.316524+00:00
-- url     : https://prove2.me/submissions/470e8c14-e21a-45c1-9a2a-2a3d8f2d6cd2

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf
namespace LateralTheory.E.LeafGlueProperPf
theorem _root_.solution {X : Type} [TopologicalSpace X] {U V : Set X} (hU : IsIrreducible U) (hV : IsIrreducible V)
    (hVo : IsOpen U) (hi : (U ∩ V).Nonempty) (hc : U ∪ V = Set.univ) : IrreducibleSpace X := by
  have h1 : V ⊆ closure (V ∩ U) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen hV.2 hVo (by rwa [Set.inter_comm])
  have h2 : closure U = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hc]
    exact Set.union_subset subset_closure (h1.trans (closure_mono Set.inter_subset_right))
  have := hU.closure
  rw [h2] at this
  exact (irreducibleSpace_def X).2 this
end LateralTheory.E.LeafGlueProperPf
