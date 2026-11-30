-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafHomLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:37.997035+00:00
-- url     : https://prove2.me/submissions/de1dec79-3760-4bb6-a08d-ba248660c854

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_f6.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHomLocPf
import Theorems.hex_59.hex_1c.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___surj_fd9ed619809f
import Theorems.hex_4f.hex_9a.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_lift_cyc
import Theorems.hex_1a.hex_61.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_cyc_i
import Theorems.hex_10.hex_9e.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___zero_iff_608c66ca9983
import Theorems.hex_60.hex_7a.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_nat_i
import Theorems.hex_25.hex_e3.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_nat___a55410d7ca26
import Theorems.hex_51.hex_ab.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_cm_i
import Theorems.hex_41.hex_16.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_hm___7301f141a4f9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open HomLocPf
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : LeafHomLoc := by
  intro R _ K L φ n hinj hsurj
  refine ⟨⟨fun {X} a b h => ?_⟩, ⟨fun {U} s => ?_⟩⟩
  · change ((HomologicalComplex.homologyMap φ n).app X).hom a = ((HomologicalComplex.homologyMap φ n).app X).hom b at h
    obtain ⟨y, hy⟩ := π_surj K n X (a - b)
    have hb : Bdy L n X (((φ.f n).app X).hom (((K.iCycles n).app X).hom y)) := by
      rw [← cm_i, ← π_zero_iff, ← hm_π, hy, map_sub, h, sub_self]
    obtain ⟨S, hS, hSx⟩ := hinj X _ (cyc_i K n X y) hb
    refine Scheme.etaleTopology.superset_covering ?_ hS
    intro V f hf
    rw [Presheaf.equalizerSieve_apply]
    change ((K.homology n).map f.op).hom a = ((K.homology n).map f.op).hom b
    rw [← sub_eq_zero, ← map_sub, ← hy, nat_π, π_zero_iff, ← nat_i]
    exact hSx f hf
  · obtain ⟨y, rfl⟩ := π_surj L n _ s
    obtain ⟨S, hS, hSx⟩ := hsurj (op U) _ (cyc_i L n _ y)
    refine Scheme.etaleTopology.superset_covering ?_ hS
    intro V f hf
    obtain ⟨x', hx', hb⟩ := hSx f hf
    obtain ⟨y', rfl⟩ := lift_cyc K n _ x' hx'
    refine ⟨((K.homologyπ n).app (op V)).hom y', ?_⟩
    change ((HomologicalComplex.homologyMap φ n).app (op V)).hom (((K.homologyπ n).app (op V)).hom y') =
      ((L.homology n).map f.op).hom (((L.homologyπ n).app (op U)).hom y)
    rw [hm_π, nat_π, ← sub_eq_zero, ← map_sub, π_zero_iff, map_sub, cm_i, ← nat_i]
    exact hb
end LateralTheory.CohomologicalPurity.TubeCut
