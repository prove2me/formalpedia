-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.sg_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:43:38.569637+00:00
-- url     : https://prove2.me/submissions/00f79cad-b690-4835-b21b-9a67ddcb39f0

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_f0.hex_d7.Thm_Formalism_L2_KerInert_AlgP_translation_operator_analytic
import Theorems.hex_dd.hex_e7.Thm_Formalism_L2_Th1_F_sgStarBasic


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
theorem _root_.solution (L : PeriodPair) (u : ℂ) : AnalyticOnNhd ℂ (opU L u (sgStar L)) Set.univ :=
  translation_operator_analytic L u (sgStarBasic L).1
end Formalism.L2.KerInert.AlgP
