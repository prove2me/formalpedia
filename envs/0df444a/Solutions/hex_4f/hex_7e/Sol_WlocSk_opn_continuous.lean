-- Prove2me | solution 1 for WlocSk.opn_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:04:15.013461+00:00
-- url     : https://prove2.me/submissions/a9c7bf19-de75-40f5-8736-9e052f33ef3d

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_0c.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_OpnContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Matrix
open scoped ENNReal
open WlocSk
attribute [local instance] WlocSk.instAlgCLM
attribute [local instance] WlocSk.instModCLM
namespace WlocSk
theorem _root_.solution (k r : ℕ) :
    Continuous fun m : Formalism.QuantumDeterminants.Mt k r => Formalism.L2.SG.WuDecay.opn (Matrix.of m) := by
  unfold Formalism.L2.SG.WuDecay.opn
  have : Continuous fun m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (2 * r + k + 1)) m := by
    let L : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin (2 * r + k + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (2 * r + k + 1))) :=
      { toFun := fun m => Matrix.toEuclideanCLM (𝕜 := ℂ) m
        map_add' := fun a b => map_add _ a b
        map_smul' := fun a b => map_smul _ a b }
    exact L.continuous_of_finiteDimensional
  exact continuous_norm.comp (this.comp continuous_id)
end WlocSk
