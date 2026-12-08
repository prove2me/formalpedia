-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.L1.anIso_constantCoeff_dblInt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:50.347619+00:00
-- url     : https://prove2.me/submissions/1ef4f476-97e9-45bc-bf97-bf375a367454

import Mathlib
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
import Definitions.hex_4e.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
theorem solution (e : PowerSeries K) :
    PowerSeries.constantCoeff (C.dblInt e) = 0 := by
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
  | (try unfold PowerSeries.constantCoeff; try unfold C.dblInt; first | rfl | ring | abel | norm_num | simp_all | grind)
