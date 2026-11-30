-- Prove2me | solution 1 for Formalism.MainNotions.MinorIntegralityTorus.e_mem_XS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:53:09.181419+00:00
-- url     : https://prove2.me/submissions/9bfd2e29-eac0-4b48-a7b6-f3604598f5de

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
import Theorems.hex_d1.hex_97.Thm_Formalism_MainNotions_MinorIntegralityTorus_one_mem_zpow
import Theorems.hex_72.hex_6c.Thm_Formalism_MainNotions_MinorIntegralityTorus_ddS_ideal_ne
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.MinorIntegralityTorus
theorem _root_.solution {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (a : Fin D.R.rS) : F0.e a ∈ XS D F0 := by
  unfold XS ddS
  apply Submodule.subset_span
  refine ⟨a, 1, ?_, (one_smul _ _).symm⟩
  convert one_mem_zpow _ (ddS_ideal_ne D) (D.R.rS - (a : ℕ))
  have := a.isLt
  omega
end Formalism.MainNotions.MinorIntegralityTorus
