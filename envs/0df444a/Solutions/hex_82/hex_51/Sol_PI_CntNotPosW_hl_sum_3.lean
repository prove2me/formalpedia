-- Prove2me | solution 3 for PI.CntNotPosW.hl_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:57.452659+00:00
-- url     : https://prove2.me/submissions/065f9bec-db11-4f28-8c86-f848dead97f2

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable (S : HSpace E)
theorem solution {ι : Type} (s : Finset ι) (x : ι → S.V) (z : S.V) :
    S.hT (∑ i ∈ s, x i) z = ∑ i ∈ s, S.hT (x i) z := by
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
  | (try unfold S.hT; first | rfl | ring | abel | norm_num | simp_all | grind)
