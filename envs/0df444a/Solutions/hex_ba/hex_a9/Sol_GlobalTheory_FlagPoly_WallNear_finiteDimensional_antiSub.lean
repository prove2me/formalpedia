-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallNear.finiteDimensional_antiSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:08.32878+00:00
-- url     : https://prove2.me/submissions/6d687b32-144f-4cdf-acc5-5389eb730beb

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisibleStatement
import Definitions.hex_b4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominantStatement
import Definitions.hex_17.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOnWallsNearDiscriminant
import Theorems.hex_10.hex_59.Thm_GlobalTheory_FlagPoly_WallNear_finite_deg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallNear
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallNear
theorem _root_.solution (j n : ℕ) : FiniteDimensional ℝ (antiSub ι N j n) := by
  haveI := finite_deg (ι := ι) (N := N) n
  let L : antiSub ι N j n →ₗ[ℝ] ({m : (ι × Fin N) →₀ ℕ // m.degree = n} → ℝ) :=
    LinearMap.pi fun m => lcoeff ℝ m.1 ∘ₗ (antiSub ι N j n).subtype
  refine FiniteDimensional.of_injective L ?_
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext m
  by_cases hm : m.degree = n
  · simpa [L] using congrFun hP ⟨m, hm⟩
  · simpa using P.2.1.coeff_eq_zero hm
end GlobalTheory.FlagPoly.WallNear
