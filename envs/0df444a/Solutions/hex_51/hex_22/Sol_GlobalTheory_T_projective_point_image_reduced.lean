-- Prove2me | solution 1 for GlobalTheory.T.projective_point_image_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:01:33.312174+00:00
-- url     : https://prove2.me/submissions/dba5ea31-a097-4335-8257-c0bf554260f5

import Mathlib
import Definitions.hex_c7.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectivePointImageReduced
import Mathlib
import Definitions.hex_45.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartPoint
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_ad.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectivePointImageReducedStatement
import Theorems.hex_31.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_closure_reduced_dominant
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (N : ℕ) (x : Fin (N + 1) → Ω) (hx : x ≠ 0), IsReduced (point ℚ x hx).image ∧ IsDominant (point ℚ x hx).toImage := by
  first | exact @GlobalTheory.CompanionTheory.Ar.SncRes.closure_reduced_dominant | exact GlobalTheory.CompanionTheory.Ar.SncRes.closure_reduced_dominant | (intros; apply GlobalTheory.CompanionTheory.Ar.SncRes.closure_reduced_dominant <;> assumption)
end _root_.GlobalTheory.T
