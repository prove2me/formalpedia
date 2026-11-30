-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_pairing_lift_comp_inr_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:51.929058+00:00
-- url     : https://prove2.me/submissions/2493d853-1c57-4a63-80aa-7cb1d837a7d0

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
import Theorems.hex_a8.hex_a6.Thm_LateralTheory_EtaleFoundations_conePf_sm_mzero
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.conePf
noncomputable section
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]
variable {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
namespace LateralTheory.EtaleFoundations.conePf
theorem _root_.solution (hc : τ.Compat τ' f (𝟙 J) u) (U : Scheme.{0}) (w : ℤ) :
    ((σ τ τ' f u hc).lift U w).comp (Q2 f U w) = (secL ((mappingCone.inr u).f w) U).comp (τ'.lift U w) := by
  classical
  refine DirectSum.linearMap_ext _ fun p => TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, Q2, Pair.lift, DirectSum.toModule_lof, DirectSum.lmap_lof, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, LinearMap.id_apply]
  show σmul τ τ' f u U _ _ _ p.2 _ b = _
  rw [σmul_apply, ← sm_comp, ← sm_comp, mappingCone.inr_f_fst_v, mappingCone.inr_f_snd_v, sm_id, sm_zero, map_zero,
    LinearMap.zero_apply, sm_mzero, zero_add]
end LateralTheory.EtaleFoundations.conePf
