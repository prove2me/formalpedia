-- Prove2me | solution 1 for GroundTheory.Global.continuous_adelicChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:58:48.16563+00:00
-- url     : https://prove2.me/submissions/717927e9-4a1d-48cc-93b9-81da5d0ddc19

import Mathlib
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_45.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteTraceAlgebraMap
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Theorems.hex_99.hex_5c.Thm_GroundTheory_Global_continuous_infiniteTrace
import Theorems.hex_96.hex_b0.Thm_GroundTheory_Global_isOpen_finiteInvDifferent
import Theorems.hex_0e.hex_54.Thm_GroundTheory_Global_adelicChar_eq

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
theorem _root_.solution : Continuous (adelicChar K) := by
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨k, hk⟩ := exists_sub_mem_finiteInvDifferent x0.2
  have hU : IsOpen {x : 𝔸[K] | x.2 - algebraMap K _ k ∈ finiteInvDifferent K} :=
    (isOpen_finiteInvDifferent K).preimage (continuous_snd.sub continuous_const)
  have heq : (fun x : 𝔸[K] => 𝐞 (-infiniteTrace K (x.1 - algebraMap K _ k))) =ᶠ[𝓝 x0]
      adelicChar K :=
    Filter.eventually_of_mem (hU.mem_nhds hk) fun x hx => (adelicChar_eq x hx).symm
  refine ContinuousAt.congr ?_ heq
  exact (Real.continuous_fourierChar.comp ((continuous_infiniteTrace K).comp
    (continuous_fst.sub continuous_const)).neg).continuousAt
end GroundTheory.Global
