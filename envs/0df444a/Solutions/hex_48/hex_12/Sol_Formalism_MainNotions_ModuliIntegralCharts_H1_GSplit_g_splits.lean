-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.GSplit.g_splits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:43:04.19435+00:00
-- url     : https://prove2.me/submissions/4497bb6c-2590-4d6d-b9b6-54f90ae604bc

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Theorems.hex_78.hex_c1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GSplit_split_of_ncard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GSplit
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.GSplit
theorem _root_.solution (D : D7) (i : Fin 2) :
    (normalizedFactors (Ideal.span {((D.host.g i : ℕ) : 𝓞 D.host.E)})).card = Module.finrank ℚ D.host.E ∧
      (normalizedFactors (Ideal.span {((D.host.g i : ℕ) : 𝓞 D.host.E)})).Nodup :=
  split_of_ncard (D.host.g_prime i) (D.nd.g_split i)
end Formalism.MainNotions.ModuliIntegralCharts.H1.GSplit
