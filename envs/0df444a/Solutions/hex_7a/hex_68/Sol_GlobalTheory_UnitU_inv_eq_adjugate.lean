-- Prove2me | solution 1 for GlobalTheory.UnitU.inv_eq_adjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T20:53:12.251081+00:00
-- url     : https://prove2.me/submissions/3a6d689f-4096-475b-9c4e-d23c63d1301a

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Theorems.hex_01.hex_9e.Thm_GlobalTheory_UnitU_mem_UX_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.UnitU
variable {D : D7} {ρ : ℕ}
namespace GlobalTheory.UnitU
theorem _root_.solution (u : UX D ρ) :
    (u⁻¹).1.1 = u.1.1.adjugate := by
  have hu : (u.1.1 : Matrix (Fin ρ) (Fin ρ) (AE D)) ∈ uniSet D ρ := (mem_UX_iff u.1).1 u.2
  have h1 : u.1.1 * u.1.1.adjugate = 1 := by rw [Matrix.mul_adjugate, det_of_mem hu, one_smul]
  have h2 : (u⁻¹).1.1 * u.1.1 = 1 := by rw [Subgroup.coe_inv, Units.inv_mul]
  calc (u⁻¹).1.1 = (u⁻¹).1.1 * (u.1.1 * u.1.1.adjugate) := by rw [h1, Matrix.mul_one]
    _ = ((u⁻¹).1.1 * u.1.1) * u.1.1.adjugate := (Matrix.mul_assoc _ _ _).symm
    _ = u.1.1.adjugate := by rw [h2, Matrix.one_mul]
end GlobalTheory.UnitU
