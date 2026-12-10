-- Prove2me | solution 1 for Formalism.L2.KerInert.unit_substitution_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:09.526279+00:00
-- url     : https://prove2.me/submissions/13b72ac2-4542-4958-bab0-88d088d27bd3

import Definitions.hex_fe.hex_b3.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmissibleEleventhInert
import Definitions.hex_b6.hex_c4.Def_Formalism_LocalToGlobal_InertKernelTheory_FinalB
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_37.hex_ce.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_OneCopyTh1SOfIsom
import Definitions.hex_7e.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApproxTheta
import Theorems.hex_1b.hex_7b.Thm_Formalism_L2_KerInert_genus_one_witt_exists
import Theorems.hex_f3.hex_d8.Thm_Formalism_L2_KerInert_Dict_biaddInert_of
import Theorems.hex_cd.hex_89.Thm_Formalism_L2_KerInert_ModelP_biaddInertAll_of
import Theorems.hex_61.hex_38.Thm_Formalism_L2_KerInert_ModelP_endIntInertAll_of
import Theorems.hex_36.hex_bc.Thm_Formalism_L2_KerInert_ModelP_phNormOKInertAll_of
import Theorems.hex_36.hex_7a.Thm_Formalism_L2_KerInert_Sigma_secondEisensteinAlgebraic
import Theorems.hex_3d.hex_3f.Thm_Formalism_L2_KerInert_Sigma_sigmaCurveInert_of
import Theorems.hex_84.hex_54.Thm_Formalism_L2_KerInert_endomorphisms_integral_inert
import Theorems.hex_83.hex_23.Thm_Formalism_L2_KerInert_phi_norm_inert_prime
import Theorems.hex_1e.hex_c6.Thm_Formalism_L2_KerInert_unitSubstLoc_of_model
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
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.KerInert
theorem _root_.solution : UnitSubstLoc :=
  unitSubstLoc_of_model (ModelP.endIntInertAll_of endomorphisms_integral_inert genus_one_witt_exists)
    (ModelP.phNormOKInertAll_of phi_norm_inert_prime endomorphisms_integral_inert genus_one_witt_exists)
    (ModelP.biaddInertAll_of (Dict.biaddInert_of (Sigma.sigmaCurveInert_of Sigma.invAlg' Sigma.secondEisensteinAlgebraic))
      genus_one_witt_exists)
end Formalism.L2.KerInert
