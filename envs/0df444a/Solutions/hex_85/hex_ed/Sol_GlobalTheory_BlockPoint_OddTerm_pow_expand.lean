-- Prove2me | solution 1 for GlobalTheory.BlockPoint.OddTerm.pow_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:58:02.6841+00:00
-- url     : https://prove2.me/submissions/6bfd57c5-98d4-49ed-9dc4-0f8f6668788d

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_d6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricLineExp
import Definitions.hex_a2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormPowersLinear
import Definitions.hex_f8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionSwapLineFamilyStatement
import Definitions.hex_c6.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoFlagRationalSectionsStatement
import Definitions.hex_e3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleRegularBaseFirstStatement
import Definitions.hex_5e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleRegularBaseSecondStatement
import Definitions.hex_7a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricCurvature
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.BlockPoint
open GlobalTheory.Cartier GlobalTheory.CovTest.SwapLine
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockPoint GlobalTheory.BlockPoint.OddTerm
open HermLB
namespace GlobalTheory.BlockPoint.OddTerm
theorem _root_.solution (j : ℕ) : ((X 3 + X 4 - 2 * X 0) ^ (2 * j) : MvPolynomial (Fin 5) ℝ) = (X 4 - X 3) ^ (2 * j) +
    ∑ i ∈ Finset.range j, 4 * ((X 4 - X 0) * ((X 3 - X 0) *
      ((X 3 + X 4 - 2 * X 0) ^ (2 * i) * (X 4 - X 3) ^ (2 * (j - 1 - i))))) := by
  have := (Commute.all ((X 3 + X 4 - 2 * X 0) ^ 2 : MvPolynomial (Fin 5) ℝ) ((X 4 - X 3) ^ 2)).geom_sum₂_mul j
  rw [pow_mul, pow_mul, ← sub_eq_iff_eq_add', ← this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_mul, pow_mul]
  ring
end GlobalTheory.BlockPoint.OddTerm
