-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CountAt.tau_mem_UP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:55.920905+00:00
-- url     : https://prove2.me/submissions/0de7b79a-9079-42cf-81b0-a5ed3d737b90

import Mathlib
import Definitions.hex_1d.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TauTau
import Definitions.hex_54.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TauSecondValue
import Theorems.hex_04.hex_75.Thm_Formalism_L2_SG_Pf_CountAt_sconj_up
import Theorems.hex_67.hex_85.Thm_Formalism_L2_SG_Pf_CountAt_tau_second_value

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.ProdE Formalism.L2.SG.Pf.ProdEP2Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CountAt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D)
namespace Formalism.L2.SG.Pf.CountAt
theorem _root_.solution {x : GG p} (hx : x ∈ UP p) : tau p x ∈ UP p :=
  ⟨hx.1, by rw [tau_second_value]; exact sconj_up p hx.2⟩
end Formalism.L2.SG.Pf.CountAt
