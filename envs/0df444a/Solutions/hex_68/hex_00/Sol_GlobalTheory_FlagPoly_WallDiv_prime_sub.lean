-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.prime_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:30.462965+00:00
-- url     : https://prove2.me/submissions/abd29959-a8e6-4fc8-9198-735ce637ccac

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_f2.hex_5b.Thm_GlobalTheory_FlagPoly_WallDiv_sub_dvd_iff
import Theorems.hex_4a.hex_c1.Thm_P2M_GlobalTheory_FlagPoly_WallDiv_sub_ne_zero__66ad44dd2481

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
theorem _root_.solution {a b : σ} (hab : a ≠ b) : Prime (X a - X b : MvPolynomial σ ℝ) := by
  refine ⟨sub_ne_zero' hab, ?_, ?_⟩
  · intro h
    have := (sub_dvd_iff hab 1).1 h.dvd
    simp at this
  · intro p q h
    rw [sub_dvd_iff hab, map_mul, mul_eq_zero] at h
    rw [sub_dvd_iff hab, sub_dvd_iff hab]; exact h
end GlobalTheory.FlagPoly.WallDiv
