-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ER.fold_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:38:17.735499+00:00
-- url     : https://prove2.me/submissions/df3193b5-f4c0-4ee3-ac74-09b7a2a7e253

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
import Theorems.hex_c9.hex_00.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_fold_smooth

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
theorem _root_.solution (hSm : CVSmooth) (hCg : CVCongr) (hCm : CVComm) (s : ℂ) (x : Bool × ℝ) :
    ∀ (a : List (Bool × ℝ)) (H : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) H →
      EqG (a.foldr (opL k r s) (opL k r s x H)) (opL k r s x (a.foldr (opL k r s) H))
  | [], _, _ => fun _ _ => rfl
  | y :: a, H, h => by
    intro g hg
    have ih := solution hSm hCg hCm s x a H h
    have h1 : EqG (opL k r s y (a.foldr (opL k r s) (opL k r s x H)))
        (opL k r s y (opL k r s x (a.foldr (opL k r s) H))) :=
      hCg k r Wp Wq s _ _ _ (fold_smooth hSm s a _ (hSm k r Wp Wq s _ H h))
        (hSm k r Wp Wq s _ _ (fold_smooth hSm s a H h)) ih
    rw [List.foldr_cons, List.foldr_cons, h1 g hg]
    exact hCm k r Wp Wq s _ _ (a.foldr (opL k r s) H) (fold_smooth hSm s a H h) g hg
end Formalism.FourierDecayAlt.P.CutMP.ER
