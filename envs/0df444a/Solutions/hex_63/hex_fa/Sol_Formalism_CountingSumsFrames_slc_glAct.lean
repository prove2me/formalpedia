-- Prove2me | solution 1 for Formalism.CountingSumsFrames.slc_glAct
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:53:31.522797+00:00
-- url     : https://prove2.me/submissions/e2976566-2003-4d4e-9695-1e13d76740b5

import Definitions.hex_2a.hex_c1.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_WeightSpaceDimensionMonotone
import Definitions.hex_1a.hex_39.Def_Formalism_PolynomialDimension_MultinomialDepth_MonoCount
import Theorems.hex_47.hex_d6.Thm_Formalism_CountingSumsFrames_sl_mul
import Theorems.hex_ea.hex_c0.Thm_Formalism_CountingSumsFrames_isL_monomial_ltr
import Theorems.hex_49.hex_55.Thm_Formalism_CountingSumsFrames_isF_monomial_frst
import Theorems.hex_92.hex_9f.Thm_Formalism_CountingSumsFrames_monomial_split
import Theorems.hex_5d.hex_05.Thm_Formalism_CountingSumsFrames_glAct_isF
import Theorems.hex_a5.hex_a4.Thm_Formalism_CountingSumsFrames_killL_of_isL
import Theorems.hex_3b.hex_16.Thm_Formalism_GM_DimensionMonotonicity_glAct_mul_kill


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CountingSumsFrames
open MvPolynomial Finset Formalism.GM.DimensionMonotonicity Formalism.GM.M
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}
namespace Formalism.CountingSumsFrames
theorem _root_.solution (L : Letters N) {j0 J : ℕ} (hJ : J ≤ j0) (c d : Fin r) (m : Fin N × Fin r →₀ ℕ)
    (x : MvPolynomial (Fin N × Fin r) ℚ_[p]) :
    slc (fsj N r j0) m (glAct p L J c d x) = glAct p L J c d (slc (fsj N r j0) m x) := by
  induction x using MvPolynomial.induction_on' with
  | monomial m' a =>
    rw [monomial_split (fsj N r j0) m' a,
      glAct_mul_kill L J c d _ (killL_of_isL hJ (isL_monomial_ltr _ m' 1)),
      sl_mul _ m (glAct_isF L j0 J c d (isF_monomial_frst _ m' a)) (isL_monomial_ltr _ m' 1),
      sl_mul _ m (isF_monomial_frst _ m' a) (isL_monomial_ltr _ m' 1), map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
end Formalism.CountingSumsFrames
