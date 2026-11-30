-- Prove2me | solution 1 for GroundTheory.LocalField.ramificationIndex_fixingSubgroup_lubinTateField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:14:41.420174+00:00
-- url     : https://prove2.me/submissions/205c30f4-a678-4dce-828f-4ef4d3559654

import Mathlib
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_c9.hex_fc.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityMap
import Definitions.hex_d3.hex_d4.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormFormula
import Definitions.hex_12.hex_69.Def_GroundTheory_LocalFields_LubinTateReciprocity
import Theorems.hex_9d.hex_2d.Thm_GroundTheory_LocalField_Abstract_index_eq_mul
import Theorems.hex_cb.hex_7a.Thm_GroundTheory_LocalField_FormalGroup_residueDegree_lubinTateField
import Theorems.hex_5b.hex_85.Thm_GroundTheory_LocalField_inertiaDegree_unramifiedDegree_fixingSubgroup
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup IntermediateField
open GroundTheory GroundTheory.LocalField
open Abstract
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
include hπ hf
namespace GroundTheory.LocalField
theorem _root_.solution {n : ℕ} (hn : 0 < n) :
    Abstract.ramificationIndex (unramifiedDegree K Ω) (lubinTateField Ω hπ hf n).fixingSubgroup =
      Module.finrank K (lubinTateField Ω hπ hf n) := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed K
  have h := index_eq_mul unramifiedDegree_surjective (lubinTateField Ω hπ hf n).fixingSubgroup
  rw [inertiaDegree_unramifiedDegree_fixingSubgroup, residueDegree_lubinTateField hπ hf hn,
    mul_one, ← finrank_eq_fixingSubgroup_index] at h
  exact h.symm
end GroundTheory.LocalField
