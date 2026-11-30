-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DS.dsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:53:27.095165+00:00
-- url     : https://prove2.me/submissions/ccfdf682-c375-46cb-83d2-090a37b06b0c

import Mathlib
import Definitions.hex_c5.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_JetCones_KTypePosCone
import Definitions.hex_86.hex_f6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_TopUniq
import Definitions.hex_01.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ExistsDiagonalCongrOfSimilitudeDistinctEigenvalu
import Theorems.hex_c8.hex_73.Thm_CompanionTheory_D_LK_discrete_series_unique_of
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra Finset GlobalTheory.CompanionTheory.DS
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DS
namespace GlobalTheory.CompanionTheory.DS
theorem _root_.solution : GlobalTheory.CompanionTheory.DS.DSUnique :=
  fun n ε lam H H' _ _ _ _ σ σ' a b c =>
    CompanionTheory.D.LK.discrete_series_unique_of n ε lam H' H σ' σ a c b
end GlobalTheory.CompanionTheory.DS
