-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.op_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:06:32.760151+00:00
-- url     : https://prove2.me/submissions/c9857a8e-2fac-4ad3-8543-e6676f8cb359

import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_ba.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_92.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually
import Theorems.hex_fd.hex_4e.Thm_Formalism_FourierDecayAlt_P5_HerC_opL_eq_zero_of_eventually
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply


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
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P5.HerC
theorem _root_.solution (X : ActualOps k r z z' π π') (l : Fin r) (i : Fin 6) (Φ : RadSp k r z z' π π')
    (U : Set (Fin r → ℂ)) (hU : IsOpen U) (K : Set (Mx k r)) (h : ∀ c' ∈ U, VanOut Φ c' K) :
    ∀ c ∈ U, VanOut (X.op l i Φ) c K := by
  intro c hc g hg hgK
  rw [X.op_apply l i Φ]
  show opL l i (fun c' => (Φ : Fn k r (Wq →L[ℂ] Wp)) c' g) c = 0
  apply opL_eq_zero_of_eventually
  filter_upwards [hU.mem_nhds hc] with c' hc'
  exact h c' hc' g hg hgK
end Formalism.FourierDecayAlt.P5.HerC
