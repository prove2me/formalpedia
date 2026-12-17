-- Prove2me | solution 1 for GlobalTheory.ChernReal.swap_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:53:27.019502+00:00
-- url     : https://prove2.me/submissions/f62ae5c5-2310-4888-97bf-4f848af95cce

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyIsHomogeneous
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormsFrameIndependentClosedStatement
import Definitions.hex_d3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernRealClosed
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_02.hex_21.Thm_GlobalTheory_CxForm_swap_dz
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernReal
open Matrix Filter Topology MvPolynomial
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ComplexConjugate ComplexOrder
variable {n : ℕ}
namespace GlobalTheory.ChernReal
theorem _root_.solution (x : Fin n × Fin n) : swap (sym x.swap : Alt n) = -(sym x : Alt n) := by
  change swap (dz x.2 * dzb x.1) = -(dz x.1 * dzb x.2)
  rw [map_mul, (swap_dz _).1, (swap_dz _).2, dz, dzb]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
end GlobalTheory.ChernReal
