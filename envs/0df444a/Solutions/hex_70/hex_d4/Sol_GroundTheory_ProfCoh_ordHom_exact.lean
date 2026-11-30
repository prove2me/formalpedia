-- Prove2me | solution 1 for GroundTheory.ProfCoh.ordHom_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T00:35:10.50508+00:00
-- url     : https://prove2.me/submissions/959bb229-a981-470e-87db-da49cbf6460a

import Mathlib
import Definitions.hex_23.hex_b3.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_UnitsLattice
import Definitions.hex_58.hex_60.Def_GroundTheory_LocalFields_NormalLattice
import Definitions.hex_cc.hex_c1.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ModNEquivOfSurjectiveApplyModNRep
import Theorems.hex_fc.hex_07.Thm_GroundTheory_ProfCoh_ordHom_apply
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_1a.hex_72.Thm_GroundTheory_LocalField_mem_range_unitsIncl_iff
import Theorems.hex_73.hex_1d.Thm_GroundTheory_LocalField_normalizedValuation_eq_exp_ord
import Theorems.hex_44.hex_26.Thm_GroundTheory_LocalField_ord_unit
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_8e.hex_a0.Thm_GroundTheory_ProfCoh_coe_torsNRep_apply
import Theorems.hex_ad.hex_3b.Thm_GroundTheory_ProfCoh_modNRep_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_torsNRep_apply
attribute [local simp] GroundTheory.ProfCoh.modNRep_mk



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
universe u
open GroundTheory.LocalField ValuativeRel IsLocalRing
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {F}
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Exact (unitsIncl F).toAdditive (ordHom F) := by
  intro x
  rw [ordHom_apply]
  constructor
  · intro h
    have h0 : ord ((x.toMul : Fˣ) : F) = 0 := congrArg ULift.down h
    have h1 : normalizedValuation F ((x.toMul : Fˣ) : F) = 1 := by
      rw [normalizedValuation_eq_exp_ord x.toMul.ne_zero, h0, neg_zero, WithZero.exp_zero]
    obtain ⟨u, hu⟩ := mem_range_unitsIncl_iff.mpr h1
    exact ⟨Additive.ofMul u, by simp [hu]⟩
  · rintro ⟨u, rfl⟩
    apply ULift.ext
    simp [ord_unit]
end GroundTheory.ProfCoh
