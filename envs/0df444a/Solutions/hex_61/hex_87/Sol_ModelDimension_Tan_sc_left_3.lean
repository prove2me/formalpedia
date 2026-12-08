-- Prove2me | solution 3 for ModelDimension.Tan.sc_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:30:48.653433+00:00
-- url     : https://prove2.me/submissions/19ce87c0-73ca-4ad1-8650-9211e4072848

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
theorem solution {S : Scheme.{0}} (x : Spec (CommRingCat.of R) ⟶ S) (c : R) :
    (sc x c).left = Spec.map (CommRingCat.ofHom (epsMul c)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold left; try unfold Spec.map; try unfold CommRingCat.ofHom; first | rfl | ring | abel | norm_num | simp_all | grind)
