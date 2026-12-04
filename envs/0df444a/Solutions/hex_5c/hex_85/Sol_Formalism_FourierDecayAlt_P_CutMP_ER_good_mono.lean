-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.good_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:42:42.216287+00:00
-- url     : https://prove2.me/submissions/46769be5-7146-45ba-b690-c8b5df7705fb

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Theorems.hex_63.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_inCC_mono
import Theorems.hex_48.hex_cd.Thm_Formalism_FourierDecayAlt_P_DifferentialOperatorClasses_inCC_mono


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
theorem _root_.solution {D : B.RealPlaceData k r Wp Wq} {A : ℝ} {m m' : ℕ} {c : ℝ} (hm : m' ≤ m)
    {H : B.Mat k r → (Wq →L[ℂ] Wp)} (h : Good D A m c H) : Good D A m' c H :=
  ⟨h.1, inCC_mono hm h.2.1, h.2.2⟩
end Formalism.FourierDecayAlt.P.CutMP.ER
