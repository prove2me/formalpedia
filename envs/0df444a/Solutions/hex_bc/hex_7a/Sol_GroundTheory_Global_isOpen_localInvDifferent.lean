-- Prove2me | solution 1 for GroundTheory.Global.isOpen_localInvDifferent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:12.124196+00:00
-- url     : https://prove2.me/submissions/3d3af271-3627-495b-bf2e-12f96ed44ce0

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar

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
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    IsOpen (localInvDifferent v : Set (v.adicCompletion K)) :=
  AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (Filter.mem_of_superset
    ((Valued.isOpen_valuationSubring (v.adicCompletion K)).mem_nhds (zero_mem _))
    fun _ hx => mem_localInvDifferent_of_mem hx)
end GroundTheory.Global
