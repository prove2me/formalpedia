-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.sub_dvd_of_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:14:14.745859+00:00
-- url     : https://prove2.me/submissions/e0808d33-86cb-4138-b9e5-f065e4e19a7f

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_f2.hex_5b.Thm_GlobalTheory_FlagPoly_WallDiv_sub_dvd_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {σ : Type} [DecidableEq σ]
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution {a b : σ} (hab : a ≠ b) (s : σ → σ)
    (hs : Function.update id a b ∘ s = Function.update id a b) (P : MvPolynomial σ ℝ)
    (hP : rename s P = -P) : (X a - X b : MvPolynomial σ ℝ) ∣ P := by
  rw [sub_dvd_iff hab]
  have := congrArg (rename (Function.update id a b)) hP
  rw [rename_rename, hs, map_neg] at this
  exact self_eq_neg.1 this
end GlobalTheory.FlagPoly.WallDiv
