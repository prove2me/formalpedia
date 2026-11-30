-- Prove2me | solution 1 for GroundTheory.Global.isOpen_invDifferentAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:10.230358+00:00
-- url     : https://prove2.me/submissions/a29aa7ca-c8d5-4b9a-9ddc-c51399974dfd

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Theorems.hex_96.hex_b0.Thm_GroundTheory_Global_isOpen_finiteInvDifferent
import Theorems.hex_3e.hex_b7.Thm_GroundTheory_Global_mem_invDifferentAdeles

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
theorem _root_.solution : IsOpen (invDifferentAdeles K : Set 𝔸[K]) := by
  have : (invDifferentAdeles K : Set 𝔸[K]) =
      Prod.snd ⁻¹' (finiteInvDifferent K : Set (FiniteAdeleRing (𝓞 K) K)) := by
    ext x
    exact mem_invDifferentAdeles
  rw [this]
  exact (isOpen_finiteInvDifferent K).preimage continuous_snd
end GroundTheory.Global
