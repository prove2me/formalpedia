-- Prove2me | solution 3 for ReciprocityTheory.AnForm.R.projectiveLineCoord_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:43:16.811527+00:00
-- url     : https://prove2.me/submissions/90c8664a-7aa5-4dad-98a8-29e210845e0b

import Definitions.hex_4d.hex_41.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineMultihomogClassify
import Definitions.hex_0f.hex_2f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineHomogeneousLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial OnePoint
noncomputable section
theorem solution (x : OnePoint ℂ) : projLineAffineCoordinate 1 x = fun _ => x.elim 0 (fun z => z⁻¹) := by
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
  | (try unfold projLineAffineCoordinate; try unfold x.elim; first | rfl | simp_all | ring | omega | grind | aesop)
