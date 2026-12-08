-- Prove2me | solution 1 for Formalism.L2.KerInert.inert_facts_first_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:40:56.327458+00:00
-- url     : https://prove2.me/submissions/4be9ee73-3907-4e8e-a2f2-085b4afa2af0

import Definitions.hex_90.hex_a0.Def_Formalism_LocalToGlobal_InertKernelTheory_FinalA
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Definitions.hex_5a.hex_3e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneDatumExistence
import Definitions.hex_e5.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ExistsWittSeriesInverseFormalGroupIso
import Definitions.hex_fe.hex_b3.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmissibleEleventhInert
import Theorems.hex_36.hex_7a.Thm_Formalism_L2_KerInert_Sigma_secondEisensteinAlgebraic
import Theorems.hex_84.hex_54.Thm_Formalism_L2_KerInert_endomorphisms_integral_inert
import Theorems.hex_83.hex_23.Thm_Formalism_L2_KerInert_phi_norm_inert_prime
import Theorems.hex_90.hex_7f.Thm_P2M_Formalism_L2_KerInert_Sigma_invAlg__f87bc909e53a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend
namespace Formalism.L2.KerInert
theorem _root_.solution : FactsA :=
  ⟨Sigma.invAlg', Sigma.secondEisensteinAlgebraic, endomorphisms_integral_inert, phi_norm_inert_prime⟩
end Formalism.L2.KerInert
