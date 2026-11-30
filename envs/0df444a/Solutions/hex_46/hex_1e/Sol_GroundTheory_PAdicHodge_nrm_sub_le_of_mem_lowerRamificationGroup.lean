-- Prove2me | solution 1 for GroundTheory.PAdicHodge.nrm_sub_le_of_mem_lowerRamificationGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:19:06.859967+00:00
-- url     : https://prove2.me/submissions/44ef9c97-cb5f-4417-a8cc-d15a0951597e

import Mathlib
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Theorems.hex_c0.hex_5c.Thm_GroundTheory_PAdicHodge_mem_integer_iff_nrm_le_one
import Theorems.hex_5e.hex_d4.Thm_GroundTheory_PAdicHodge_normalizedValuation_le_exp_iff
import Theorems.hex_7f.hex_2d.Thm_GroundTheory_PAdicHodge_nrm_sub_le_of_forall_integer
import Theorems.hex_3e.hex_db.Thm_GroundTheory_LocalField_mem_lowerRamificationGroup_iff_valuation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable (F : IntermediateField K Ω) [FiniteDimensional K F]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (M : IntermediateField K Ω) [FiniteDimensional K M]
    [IsGalois K M] {σ : Gal(Ω/K)} {i : ℕ}
    (hσ : AlgEquiv.restrictNormalHom M σ ∈ lowerRamificationGroup K M i) (x : M) :
    nrm K (σ x - x) ≤ unifNrm M ^ i * nrm K (x : Ω) := by
  refine nrm_sub_le_of_forall_integer M i (fun y hy ↦ ?_) x
  rw [mem_lowerRamificationGroup_iff_valuation] at hσ
  have h := hσ y ((mem_integer_iff_nrm_le_one M y).mpr hy)
  have h' := (normalizedValuation_le_exp_iff M _ ((i : ℤ) + 1)).mp (by exact_mod_cast h)
  have e : ((AlgEquiv.restrictNormalHom M σ y - y : M) : Ω) = σ y - y := by
    rw [AddSubgroupClass.coe_sub, AlgEquiv.restrictNormalHom_apply]
  rw [e] at h'
  exact_mod_cast h'
end GroundTheory.PAdicHodge
