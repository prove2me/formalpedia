-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LatticePacking_equiv_72a03654dda0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:42:42.920462+00:00
-- url     : https://prove2.me/submissions/5aeed47f-b37b-49f2-95b8-5e73e20959e4

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_26.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ImportsLast
import Theorems.hex_46.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LatticePacking_intersectionNumber_baseChange_0ac253b080d5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
namespace LatticePacking
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.LatticePacking.Statement ↔
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.LatticePacking.Statement := by
  refine ⟨fun _ ↦ LatticePacking.intersectionNumber_baseChange, fun hB ↦ ?_⟩
  intro V _ _ L hL B hB0 hsep
  have : Module.Finite ℤ L := Module.Finite.iff_fg.mpr hL
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans_faithfulSMul ℤ ℝ V
  have : Module.Free ℤ L := inferInstance
  obtain ⟨hfin, hcard⟩ := hB L (fun x ↦ ‖(x : V)‖) B hB0 (fun x y ↦ norm_add_le _ _)
    (fun k x ↦ by
      change ‖((k • x : L) : V)‖ = _
      rw [Submodule.coe_smul, norm_zsmul ℝ k (x : V), Real.norm_eq_abs])
    (fun x hx ↦ hsep x x.2 fun h ↦ hx (Subtype.ext h))
  have himg : {x : V | x ∈ L ∧ ‖x‖ ≤ 1} = Subtype.val '' {x : L | ‖(x : V)‖ ≤ 1} := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩; exact ⟨⟨x, hx⟩, hn, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact ⟨hfin.image _, hcard⟩
end LatticePacking
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
