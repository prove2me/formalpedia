-- Prove2me | solution 3 for PI.CompAtExist.muV_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:42.668633+00:00
-- url     : https://prove2.me/submissions/318b9023-9315-4d2a-9c1d-ff7f202138b4

import Mathlib
import Definitions.hex_d2.hex_a5.Def_Formalism_LocalToGlobal_AdelicCompactOpens_UniROfUniRT
import Definitions.hex_c1.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionExistence_LeOneIffOfMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CompAtExist
open NumberField IsDedekindDomain ReciprocityTheory.Aut
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
theorem solution (s : SplitPlace L) (k : L) : muV s k = Valued.v (s.i k) := by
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
  | (try unfold muV; try unfold Valued.v; try unfold s.i; first | rfl | simp_all | ring | omega | grind | aesop)
