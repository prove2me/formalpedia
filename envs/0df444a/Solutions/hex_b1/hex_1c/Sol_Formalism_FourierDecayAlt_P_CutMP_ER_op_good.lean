-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.op_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:23:57.15416+00:00
-- url     : https://prove2.me/submissions/294c1856-6569-419f-a98a-7519610fa739

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.ER
theorem _root_.solution (hSm : CVSmooth) (hCC : CVCC) (hSu : CVSupp) {D : B.RealPlaceData k r Wp Wq} {A : ℝ} {m : ℕ}
    {c : ℝ} (s : ℂ) (x : Bool × ℝ) {H : B.Mat k r → (Wq →L[ℂ] Wp)} (h : Good D A (m + (2 * r + k + 1)) c H) :
    Good D A m c (opL k r s x H) :=
  ⟨hSm k r Wp Wq s _ H h.1, hCC k r Wp Wq s _ A m H h.1 h.2.1, hSu k r Wp Wq D.z D.z' c s _ H h.1 h.2.2⟩
end Formalism.FourierDecayAlt.P.CutMP.ER
