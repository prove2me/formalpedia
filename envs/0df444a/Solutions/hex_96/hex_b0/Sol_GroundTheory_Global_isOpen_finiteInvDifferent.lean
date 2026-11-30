-- Prove2me | solution 1 for GroundTheory.Global.isOpen_finiteInvDifferent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:21:09.737055+00:00
-- url     : https://prove2.me/submissions/265c039e-164d-4f02-aee8-e137f3a702a6

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Theorems.hex_98.hex_b7.Thm_GroundTheory_Global_isOpen_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
variable (K)
namespace GroundTheory.Global
theorem _root_.solution :
    IsOpen (finiteInvDifferent K : Set (FiniteAdeleRing (𝓞 K) K)) :=
  AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (Filter.mem_of_superset
    ((isOpen_integralFiniteAdeles (R := 𝓞 K) (K := K)).mem_nhds (zero_mem _))
    fun _ ha => mem_finiteInvDifferent_of_mem_integralFiniteAdeles ha)
end GroundTheory.Global
