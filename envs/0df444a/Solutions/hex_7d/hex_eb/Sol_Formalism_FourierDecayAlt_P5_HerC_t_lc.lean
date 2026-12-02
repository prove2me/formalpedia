-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.t_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:08:35.145241+00:00
-- url     : https://prove2.me/submissions/b190ae9a-c931-44ed-a86d-441bd856c040

import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_ba.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_92.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually
import Theorems.hex_7b.hex_dc.Thm_Formalism_FourierDecayAlt_P5_HerC_t_van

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
theorem _root_.solution (X : ActualOps k r z z' π π') (Y : ℂ) (a b : Fin 2) :
    ∀ Φ ∈ lcSub k r z z' π π', X.t Y a b Φ ∈ lcSub k r z z' π π' := by
  intro Φ hΦ c hc
  obtain ⟨U, hU, hcU, K, hKc, hKG, hK0⟩ := hΦ c hc
  exact ⟨U, hU, hcU, K, hKc, hKG, fun c' hc' => t_van X Y a b Φ c' K hKc (hK0 c' hc')⟩
end Formalism.FourierDecayAlt.P5.HerC
