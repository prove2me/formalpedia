-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.sg_val_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:43:49.597487+00:00
-- url     : https://prove2.me/submissions/0908cfa1-b324-45a2-b29c-e2cc76916359

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_96.hex_f6.Thm_Formalism_L2_Th1_F_th0Const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) : opU L u (sgStar L) 0 ≠ 0 :=
  (th0Const L u).2 hu
end Formalism.L2.KerInert.AlgP
