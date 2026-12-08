-- Prove2me | solution 2 for ReciprocityTheory.AnForm.A.continuous_mdisc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:34:06.474487+00:00
-- url     : https://prove2.me/submissions/cfd296ad-ed95-44ed-a52c-10d6f888561d

import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_c8.hex_21.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open MeasureTheory ReciprocityTheory.AnForm Matrix
noncomputable section
theorem solution {D : ℕ} :
    Continuous (fun A : Fin D → Matrix (Fin D) (Fin D) ℂ => mdisc A) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold mdisc; first | fun_prop | continuity | measurability | simp_all | aesop)
