-- Prove2me | solution 2 for LevelTowerAlt.intLift_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:56.086796+00:00
-- url     : https://prove2.me/submissions/9009d191-595a-41ef-b64a-8f89c4541adc

import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
import Definitions.hex_fb.hex_80.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemOfEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights TensorProduct
theorem solution {E L : Type} [Field E] [Field L] (σ : 𝓞 E →+* L) (a : 𝓞 E) :
    algebraMap (𝓞 L) L (intLift σ a) = σ a := by 
  rfl
