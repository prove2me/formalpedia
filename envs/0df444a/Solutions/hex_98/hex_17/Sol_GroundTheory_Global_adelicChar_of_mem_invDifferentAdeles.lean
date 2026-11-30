-- Prove2me | solution 1 for GroundTheory.Global.adelicChar_of_mem_invDifferentAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:09:47.352048+00:00
-- url     : https://prove2.me/submissions/e1357333-6b03-4975-97ed-8b79de2524f2

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Theorems.hex_fe.hex_e4.Thm_GroundTheory_Global_adelicChar_algebraMap_add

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
theorem _root_.solution {y : 𝔸[K]} (hy : y ∈ invDifferentAdeles K) :
    adelicChar K y = 𝐞 (-infiniteTrace K y.1) := by
  simpa using adelicChar_algebraMap_add (0 : K) hy
end GroundTheory.Global
