-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.finite_plOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:17:41.377619+00:00
-- url     : https://prove2.me/submissions/c07a8aec-2b46-4f77-952a-667cc90f0e0b

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Theorems.hex_03.hex_93.Thm_Formalism_MainNotions_BridgeLemma_image_plOver
import Theorems.hex_37.hex_a1.Thm_Formalism_MainNotions_BridgeLemma_injOn_asIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain
variable (K : Type) [Field K] [NumberField K]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {g : ℕ} (hg : g.Prime) : (plOver K g).Finite := by
  have h := image_plOver K hg
  exact Set.Finite.of_finite_image (h ▸ Finset.finite_toSet _) (injOn_asIdeal K _)
end Formalism.MainNotions.BridgeLemma
