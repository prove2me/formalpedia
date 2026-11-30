-- Prove2me | solution 1 for LateralTheory.E.KernelLocalization.rpull_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:30.728761+00:00
-- url     : https://prove2.me/submissions/6ef3d252-cf8f-41e2-af27-bba39643eeb5

import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex CochainComplex.HomComplex LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization
variable (R : Type) [CommRing R] (F : Shv R)
namespace LateralTheory.E.KernelLocalization
theorem _root_.solution {U E U' E' : Spc} (f : U ⟶ E) (f' : U' ⟶ E') (u : U' ⟶ U) (e : E' ⟶ E) (comm : f' ≫ e = u ≫ f)
    (m n : ℤ) (h : 1 + m = n) (y : H R U F m) :
    rpull R f f' u e comm F n (bd R F f m n h y) = bd R F f' m n h (pull R u F m y) := by
  obtain ⟨y, rfl⟩ := y.mk_surjective
  refine congrArg CohomologyClass.mk (Cocycle.ext ?_)
  change (Cochain.ofHom (rmap R f f' u e comm)).comp ((mappingCone.fst ((chains R).map f)).1.comp y.1 h) (zero_add n) =
    (mappingCone.fst ((chains R).map f')).1.comp ((Cochain.ofHom ((chains R).map u)).comp y.1 (zero_add m)) h
  rw [mappingCone.ext_cochain_from_iff _ m n (by omega)]
  constructor
  · rw [← Cochain.comp_assoc_of_second_is_zero_cochain]
    simp [rmap, mappingCone.map]
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain]
    simp [rmap, mappingCone.map]
end LateralTheory.E.KernelLocalization
