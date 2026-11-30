-- Prove2me | solution 1 for P2M_GlobalTheory_ZH_ThetaSys_norm___caed8bbe56a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:41:17.177571+00:00
-- url     : https://prove2.me/submissions/6cbe184e-1617-479f-8ac3-940f0e1fc565

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime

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
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution {p : ℕ} [Fact p.Prime] (y : S.R →+* PadicAlgCl p) : ‖y (algebraMap o S.R S.ζ)‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne ((S.r * S.N) ^ 2))).1 ?_
  rw [← norm_pow, ← map_pow, ← map_pow, S.prim.pow_eq_one, map_one, map_one, norm_one]
end GlobalTheory.ZH.ThetaSys
