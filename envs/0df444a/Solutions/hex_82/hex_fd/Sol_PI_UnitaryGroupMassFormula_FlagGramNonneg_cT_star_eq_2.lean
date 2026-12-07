-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.FlagGramNonneg.cT_star_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:19.952941+00:00
-- url     : https://prove2.me/submissions/7c4cae07-20a5-4cbc-b615-928546ee5e14

import Definitions.hex_48.hex_0c.Def_Formalism_PeriodIntegrals_FlagGramNonneg
import Definitions.hex_4d.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagGramNonnegativity_HasSignatureExistsNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PI.FlagGramNonneg
open scoped ComplexOrder
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FlagGramNonneg
theorem solution {m n : Type} (M : Matrix m n ℂ) : cT (starRingEnd ℂ) M = Mᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
