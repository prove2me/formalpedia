-- Prove2me | solution 1 for Formalism.L2.Col.clS_single_eN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:39:10.106134+00:00
-- url     : https://prove2.me/submissions/6620f6a5-7475-4642-9fca-df5b0f270ebc

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} (s : Fin N) : (Pi.single s 1 : Sp E N) = Loc.eN E N s.1 := by
  funext l
  unfold Loc.eN
  rw [Pi.single_apply]
  by_cases h : l = s
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]
end Formalism.L2.Col
