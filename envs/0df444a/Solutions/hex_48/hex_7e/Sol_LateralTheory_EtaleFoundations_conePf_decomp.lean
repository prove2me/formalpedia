-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.conePf.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:37:08.720149+00:00
-- url     : https://prove2.me/submissions/973cb034-8200-43b1-b7b1-54da975a11ff

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
import Theorems.hex_4e.hex_7a.Thm_LateralTheory_EtaleFoundations_conePf_shiftB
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
theorem _root_.solution (U : Scheme.{0}) (w : ℤ) :
    (Q1 (J := J) f U w).comp (P1 f U w) + (Q2 (J := J) f U w).comp (P2 f U w) = LinearMap.id := by
  classical
  refine DirectSum.linearMap_ext _ fun p => TensorProduct.ext' fun a b => ?_
  obtain ⟨⟨p1, p2⟩, hp⟩ := p
  simp only [LinearMap.add_apply, LinearMap.comp_apply, P1, P2, Q1, Q2, DirectSum.toModule_lof, DirectSum.lmap_lof,
    TensorProduct.map_tmul, LinearMap.id_apply]
  rw [shiftB (J := J) f U p1 p2 w hp _ (by omega), ← map_add]
  congr 1
  rw [← TensorProduct.add_tmul]
  congr 1
  exact congrArg (fun φ => Sec.map φ a) (mappingCone.id_X f p1 (p1 + 1) rfl)
end LateralTheory.EtaleFoundations.conePf
