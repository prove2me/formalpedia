-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.Test.q_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:44:40.681942+00:00
-- url     : https://prove2.me/submissions/d1d5c092-ad7f-4502-8860-e8e7b0cae7c2

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
variable (S)
variable {S}
variable (S)
open GlobalTheory.ZH.ThetaSys.Test
variable {S} {p : ℕ} [Fact p.Prime] {y : S.R →+* PadicAlgCl p} (τ : S.Test p y)
namespace GlobalTheory.ZH.ThetaSys.Test
theorem _root_.solution {α : τ.X} (h : α ≠ 0) : 0 < τ.q α := by
  have hinj : Function.Injective fun n : ℤ => n • α := smul_left_injective ℤ h
  obtain ⟨n, hn⟩ := ((τ.pos.comp hinj.tendsto_cofinite).eventually_gt_atTop 0).exists
  rw [Function.comp_apply, QuadraticMap.map_smul, zsmul_eq_mul, Int.cast_mul] at hn
  by_contra h0
  nlinarith [mul_self_nonneg (n : ℝ)]
end GlobalTheory.ZH.ThetaSys.Test
