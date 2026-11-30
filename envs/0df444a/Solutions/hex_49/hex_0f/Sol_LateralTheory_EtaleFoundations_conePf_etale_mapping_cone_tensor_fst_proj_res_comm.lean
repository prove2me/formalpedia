-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.conePf.etale_mapping_cone_tensor_fst_proj_res_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:32:10.564653+00:00
-- url     : https://prove2.me/submissions/c92792d1-2755-40b3-a148-e5bbfa672d2f

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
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
theorem _root_.solution {V U : Scheme.{0}} (g : V ⟶ U) (w : ℤ) (x : Tens (mappingCone f) J U w) :
    Tens.res g (w + 1) (P1 f U w x) = P1 f V w (Tens.res g w x) := by
  classical
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (P1 f V w)]
  congr 1
  refine DirectSum.linearMap_ext _ fun p => TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, P1, Tens.res, DirectSum.toModule_lof, DirectSum.lmap_lof, TensorProduct.map_tmul,
    LinearMap.id_apply]
  congr 2
  exact sm_res _ g a
end LateralTheory.EtaleFoundations.conePf
