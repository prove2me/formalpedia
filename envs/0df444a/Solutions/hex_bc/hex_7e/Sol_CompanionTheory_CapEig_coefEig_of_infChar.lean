-- Prove2me | solution 1 for CompanionTheory.CapEig.coefEig_of_infChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:29:34.663363+00:00
-- url     : https://prove2.me/submissions/865e83f4-dc5d-433e-8393-859b8d6dc0f5

import Definitions.hex_bc.hex_6b.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEig
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Theorems.hex_45.hex_ac.Thm_CompanionTheory_CapEig_coefEig_of
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.CapEig
namespace CompanionTheory.CapEig
theorem _root_.solution (hI : PI.DSInfCharCap.DSInfCharCap) : CompanionTheory.LimBd.Main.CoefEig :=
  coefEig_of hI CompanionTheory.D.gk.admitted.k_finite_smooth
end CompanionTheory.CapEig
