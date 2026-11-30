-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.scalarDet_of_mem_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:00:39.840295+00:00
-- url     : https://prove2.me/submissions/18acb438-1e0b-4536-b1c5-26e23d29d3a3

import Mathlib
import Definitions.hex_51.hex_eb.Def_GroundTheory_AutomorphicForms_CuspidalSplittingCoeff
import Definitions.hex_bd.hex_39.Def_GroundTheory_AutomorphicForms_CuspidalSplittingPositivity
import Theorems.hex_cf.hex_5c.Thm_GroundTheory_Automorphic_Parabolic_coe_scalarDet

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
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology ComplexConjugate
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {z : GL (Fin n) F} (hz : z ∈ Subgroup.center (GL (Fin n) F)) :
    scalarDet z = z ^ n := by
  obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  have hdet : (z : Matrix (Fin n) (Fin n) F).det = a ^ n := by
    rw [← ha, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  ext1
  rw [coe_scalarDet, Units.val_pow_eq_pow_val, hdet, ← ha, map_pow]
end GroundTheory.Automorphic.Parabolic
