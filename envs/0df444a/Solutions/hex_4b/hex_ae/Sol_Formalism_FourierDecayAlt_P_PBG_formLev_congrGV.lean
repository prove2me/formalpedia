-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.formLev_congrGV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:07:18.17555+00:00
-- url     : https://prove2.me/submissions/d0f6fb36-0fc4-40fc-8e73-b9ff38f741f5

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_db.hex_4d.Thm_Formalism_FourierDecayAlt_P_PBG_actOp_congr
import Theorems.hex_72.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBG_matrix_good_level_resolvent
import Theorems.hex_87.hex_ee.Thm_Formalism_FourierDecayAlt_P_PBG_beta_congrGV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (T : D.LevTower k r Wp Wq) (s : ℂ) (j : Fin (r + 1)) (w : List C.Letter)
    (x x' y y' : Wd.Ix (Fin w.length) → B.Mat k (r - j) → (Wq →L[ℂ] Wp))
    (hx : ∀ a, ∀ g ∈ B.GV k (r - j), x a g = y a g) (hx' : ∀ a, ∀ g ∈ B.GV k (r - j), x' a g = y' a g) :
    D.formLev T s j w x x' = D.formLev T s j w y y' := by
  unfold D.formLev
  refine Finset.sum_congr rfl fun a _ => ?_
  exact beta_congrGV (T.bs j) (actOp_congr (matrix_good_level_resolvent T s j w) hx a) (hx' a)
end Formalism.FourierDecayAlt.P.PBG
