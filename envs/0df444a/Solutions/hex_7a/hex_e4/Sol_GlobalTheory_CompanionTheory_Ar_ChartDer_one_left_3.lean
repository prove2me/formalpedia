-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.ChartDer.one_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:47:24.033864+00:00
-- url     : https://prove2.me/submissions/a2a208b3-71fa-40b3-b438-bc0300b918c7

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_4b.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorOfDualHomStatement
import Definitions.hex_ac.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorSumDualNumberStatement
import Definitions.hex_7f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChartOfSmoothChart
import Theorems.hex_53.hex_4f.Thm_CoverDenseAlt_one_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartDer
open scoped TensorProduct
theorem solution {T : Scheme.{0}} {X M : Over T} [GrpObj M] : (1 : X ⟶ M).left = X.hom ≫ η[M].left := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold left; try unfold X.hom; first | rfl | simp_all | ring | omega | grind | aesop)
