-- Prove2me | solution 2 for PI.CompAtExist.muV_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:22.256825+00:00
-- url     : https://prove2.me/submissions/a3d5e4fb-e1db-4a5b-9f6f-27e6a91c71c2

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
  rfl
