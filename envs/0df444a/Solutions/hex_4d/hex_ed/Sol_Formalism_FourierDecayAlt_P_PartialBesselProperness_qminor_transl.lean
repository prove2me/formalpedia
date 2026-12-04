-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselProperness.qminor_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:28:41.234879+00:00
-- url     : https://prove2.me/submissions/7a52a00d-376e-42d1-b314-a82a9414fed4

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_52.hex_6e.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_foldT_transl
import Theorems.hex_85.hex_d7.Thm_Formalism_FourierDecayAlt_P_PBG_qminor_foldT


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : B.Mat k n) {t : ℕ}
    (a b : Fin t → Fin (2 * n + k + 1)) (u : ℂ) (Ψ : B.Mat k n → E) (g : B.Mat k n) :
    qminorOp (EabH (Hpk k n)) a b u (fun g' => Ψ (s * g')) g = qminorOp (EabH (Hpk k n)) a b u Ψ (s * g) := by
  rw [Formalism.FourierDecayAlt.P.PBG.qminor_foldT, Formalism.FourierDecayAlt.P.PBG.qminor_foldT]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [foldT_transl]
end Formalism.FourierDecayAlt.P.PartialBesselProperness
