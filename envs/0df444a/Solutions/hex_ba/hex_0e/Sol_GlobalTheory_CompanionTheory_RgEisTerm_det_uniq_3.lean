-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.RgEisTerm.det_uniq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:10:34.22758+00:00
-- url     : https://prove2.me/submissions/17cdf279-49fc-4547-b919-41b936bfda26

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_4f.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VecKapMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisTerm
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution {n R : Type} [CommRing R] [Unique n] [DecidableEq n] (F : Fintype n) (A : Matrix n n R) :
    @Matrix.det n _ F R _ A = A default default := by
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
  | (try unfold Matrix.det; try unfold default; first | rfl | ring | abel | norm_num | simp_all | grind)
