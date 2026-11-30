-- Prove2me | solution 1 for GroundTheory.Global.continuous_infiniteTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:53.201706+00:00
-- url     : https://prove2.me/submissions/eb2d7fb4-acf4-4973-96fe-7266d1316c70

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
namespace GroundTheory.Global
theorem _root_.solution : Continuous (infiniteTrace K) := by
  show Continuous fun x : InfiniteAdeleRing K =>
    ∑ w : InfinitePlace K, (w.mult : ℝ) * (extensionEmbedding w (x w)).re
  exact continuous_finsetSum _ fun w _ => continuous_const.mul (Complex.continuous_re.comp
    ((isometry_extensionEmbedding w).continuous.comp (continuous_apply w)))
end GroundTheory.Global
