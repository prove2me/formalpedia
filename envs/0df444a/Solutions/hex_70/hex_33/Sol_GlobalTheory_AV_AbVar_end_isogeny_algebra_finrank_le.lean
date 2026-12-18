-- Prove2me | solution 1 for GlobalTheory.AV.AbVar.end_isogeny_algebra_finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:49:15.622108+00:00
-- url     : https://prove2.me/submissions/1d489bd4-136b-4e9d-a8f6-9144dbd867bc

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFiniteFreeFinrankLeFourMulDimStatement
import Definitions.hex_cc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndIsogenyAlgebraFiniteFinrankLe
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_14.hex_76.Thm_GlobalTheory_T_hom_finite_free_finrank_le_four_mul_dim
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_finrank_baseChange
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
namespace GlobalTheory.AV.AbVar
theorem _root_.solution : ∀ (K : Type) [Field K] (A : AbVar K),
    Module.Finite ℚ (End0 A) ∧ Module.finrank ℚ (End0 A) ≤ 4 * A.dim * A.dim := by
  intro K _ A
  obtain ⟨hfin, hfree, hrk⟩ := GlobalTheory.T.hom_finite_free_finrank_le_four_mul_dim K A A
  haveI : Module.Finite ℤ (End A) := hfin
  haveI : Module.Free ℤ (End A) := hfree
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_baseChange]
  exact hrk
end GlobalTheory.AV.AbVar
