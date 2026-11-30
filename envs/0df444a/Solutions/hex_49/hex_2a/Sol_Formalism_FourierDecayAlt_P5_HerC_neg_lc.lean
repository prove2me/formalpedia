-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.neg_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:36:44.071547+00:00
-- url     : https://prove2.me/submissions/30734bb4-2dda-4d1e-a023-115430c9d11b

import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_ba.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_92.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P5.HerC
theorem _root_.solution {T : Module.End ℂ (RadSp k r z z' π π')} (hT : ∀ Φ ∈ lcSub k r z z' π π', T Φ ∈ lcSub k r z z' π π') :
    ∀ Φ ∈ lcSub k r z z' π π', (-T) Φ ∈ lcSub k r z z' π π' := fun Φ hΦ => by
  rw [LinearMap.neg_apply]
  exact (lcSub k r z z' π π').neg_mem (hT Φ hΦ)
end Formalism.FourierDecayAlt.P5.HerC
