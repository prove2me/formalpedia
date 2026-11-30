-- Prove2me | solution 1 for GlobalTheory.SumMaj.continuous_sz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:27.575581+00:00
-- url     : https://prove2.me/submissions/0f92911a-49a3-4d95-9918-a84045c83b5c

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSummableMajorantRationalVectorsLocallyUnif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SumMaj
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
namespace GlobalTheory.SumMaj
theorem _root_.solution : Continuous (sz : (Fin N → AF F) → ℝ) := by
  unfold sz
  refine continuous_finset_sum _ fun l _ => continuous_finset_sum _ fun w _ => ?_
  have h1 : Continuous fun u : Fin N → AF F => inf u l := by
    show Continuous fun u : Fin N → AF F => (u l).1
    exact continuous_fst.comp (continuous_apply l)
  have h2 : Continuous fun x : Ainf F => re x w :=
    Complex.continuous_re.comp ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      (continuous_apply w))
  exact continuous_abs.comp (h2.comp h1)
end GlobalTheory.SumMaj
