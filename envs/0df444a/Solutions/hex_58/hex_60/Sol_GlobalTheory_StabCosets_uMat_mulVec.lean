-- Prove2me | solution 1 for GlobalTheory.StabCosets.uMat_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:54:53.818573+00:00
-- url     : https://prove2.me/submissions/6543e34d-6291-4262-b198-20db7ffe94c1

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_6c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEqStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Theorems.hex_bf.hex_61.Thm_GlobalTheory_StabCosets_map_mulVec_incl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabCosets
open GlobalTheory.RatDiscrete IsDedekindDomain
variable (I : AutInst)
variable {I}
theorem solution {γ a} (h : IsImage I γ a) (y : Fin I.n → I.E) (v) :
    uMat (a.1 v) *ᵥ infVec I v y = infVec I v (γ *ᵥ y) := by
  obtain ⟨h1, -⟩ := h
  rw [h1 v]
  unfold infVec
  have hQQ : I.P v * (I.P v)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v))
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ (I.P v), hQQ, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    map_mulVec_incl]
