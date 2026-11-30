-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.homConst_latticeToHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:20:36.684934+00:00
-- url     : https://prove2.me/submissions/ecf5ba13-8535-4c73-a8d6-eff2288589f0

import Mathlib
import Definitions.hex_51.hex_e6.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIndependent
import Definitions.hex_27.hex_21.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicUnivAdd
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil
import Definitions.hex_a8.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIsogeny
import Theorems.hex_18.hex_51.Thm_GroundTheory_Global_Elliptic_latticeToHom_of_ne_zero
import Theorems.hex_37.hex_f0.Thm_GroundTheory_Global_Elliptic_latticeToHom_of_eq_zero
import Theorems.hex_ae.hex_8d.Thm_GroundTheory_Global_Elliptic_omegaDeriv_affinePoint
import Theorems.hex_bb.hex_30.Thm_GroundTheory_Global_Elliptic_kpush_const_smul
import Theorems.hex_de.hex_ec.Thm_GroundTheory_Global_Elliptic_map_ellEval_genericPoint
import Theorems.hex_42.hex_78.Thm_GroundTheory_Global_kpush_omegaAt
import Theorems.hex_61.hex_e9.Thm_GroundTheory_Global_omegaAt_eq_homConst_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L₁ L₂ : PeriodPair)
variable {L₁ L₂}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (α : latticeHom L₁ L₂) :
    homConst (weierstrassCurve L₁) (weierstrassCurve L₂) (latticeToHom α) = α := by
  by_cases h0 : (α : ℂ) = 0
  · rw [latticeToHom_of_eq_zero α h0, map_zero, h0]
  have e := omegaAt_eq_homConst_smul (latticeToHom α)
  have e' := congrArg (kpush (ellEval L₁)) e
  rw [kpush_omegaAt, latticeToHom_of_ne_zero α h0, map_ellEval_isogPt, kpush_const_smul,
    invariantDifferential, kpush_omegaAt, map_ellEval_genericPoint, basePoint_eq] at e'
  have e'' := congrArg omegaDeriv e'
  rw [omegaDeriv_affinePoint, ← algebraMap_smul MeroField, LinearMap.map_smul,
    omegaDeriv_affinePoint, smul_eq_mul, map_one, mul_one] at e''
  exact ((algebraMap ℂ MeroField).injective e'').symm
end GroundTheory.Global.Elliptic
