-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.Sl.KeyGen.smul_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:05:11.08759+00:00
-- url     : https://prove2.me/submissions/10a48a8f-1313-4014-a970-6d7c7b4b70ad

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d1.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyGen
variable {R : Type} [CommRing R] {Y : Scheme.{0}}
variable {p : Y ⟶ Sp R} {M : LB Y}
theorem solution (a : R) (s : SecMod p M) (i : M.ι) :
    LB.Sec.f (a • s : SecMod p M) i = constFn p _ a * LB.Sec.f s i := by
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
  | (try unfold SecMod; try unfold constFn; try unfold LB.Sec.f; first | rfl | ring | abel | norm_num | simp_all | grind)
