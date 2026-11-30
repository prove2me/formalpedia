-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.blockMulVec_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:49:28.311481+00:00
-- url     : https://prove2.me/submissions/0521966f-4978-4c14-93cf-1566dab311b6

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_37.hex_14.Thm_Formalism_FourierDecayAlt_P_PBF_castL_rfl
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (QQ : ℂ → M2 (Q.Pr V)) {n m : ℕ} (h : n = m) (u : List (Letter ℂ (Fin n)))
    (X : Ix (Fin n) → V) :
    actP (RRw QQ (u.map (castL h))) (fun z => X (z ∘ Fin.cast h)) = fun z => actP (RRw QQ u) X (z ∘ Fin.cast h) := by
  subst h
  rw [castL_rfl]
  rfl
end Formalism.FourierDecayAlt.P.PBF
