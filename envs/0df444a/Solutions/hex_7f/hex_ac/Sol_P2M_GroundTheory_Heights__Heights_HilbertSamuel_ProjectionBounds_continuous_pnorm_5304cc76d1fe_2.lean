-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_continuous_pnorm_5304cc76d1fe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:47.461629+00:00
-- url     : https://prove2.me/submissions/7f03d756-ffcd-46ab-b5e9-33bd83839fcb

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_0d.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiBounds
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
theorem solution (e : Fin (D + 1) → Ix κ) : Continuous (pnorm e) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold pnorm; first | fun_prop | continuity | measurability | simp_all | aesop)
