-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafPurNat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:04:47.461744+00:00
-- url     : https://prove2.me/submissions/34627e41-e7e1-404a-8714-6db4ed81d772

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
import Theorems.hex_36.hex_2e.Thm_LateralTheory_CohomologicalPurity_PurNatPf_purT_eq
import Theorems.hex_17.hex_8b.Thm_LateralTheory_CohomologicalPurity_PurNatPf_purOf_nat
import Theorems.hex_e3.hex_82.Thm_LateralTheory_CohomologicalPurity_PurNatPf_pull_of_right
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open PurNatPf PurPf
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : EtalePurityNaturality := by
  intro hH hCl d T hT q _ P hq P' φ n i x
  have hN : DivisorNaturality := hH.2.2.2.2.1
  have hC : IsCl d (fcl d) := pick_spec (hCl hH d)
  obtain ⟨T', a, b, ha, hb⟩ := hT P' P φ
  have hq' := unit_of φ q hq
  rw [purT_eq T q P hq, purT_eq T q P' hq', purOf_nat hN hC φ (T P) T' b hb q hq]
  have hb' : a ≫ (T P').π = T'.π ≫ sch.map (idHom P').f := by
    rw [ha]; change _ = T'.π ≫ sch.map (𝟙 _); rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have key := purOf_nat hN hC (idHom P') (T P') T' a hb' q hq' n i (pull _ (sch.map φ.g) _ _ x)
  rw [pull_of_right] at key
  · rw [key]
    change _ = purOf T' q _ n i (pull _ (sch.map (𝟙 _)) _ _ _)
    rw [CategoryTheory.Functor.map_id, pull_id]
  · change sch.map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
end LateralTheory.CohomologicalPurity
