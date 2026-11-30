-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_aeval_i2comp_c35ddef7b7fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:00:48.283073+00:00
-- url     : https://prove2.me/submissions/f417a54b-1e1c-49e4-80dc-abfccdd5ed2f

import Mathlib
import Definitions.hex_1c.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceIndex
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_95.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockPieceIndex
import Theorems.hex_54.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_mConeMap_of_homog_5c2a42fb8740
import Theorems.hex_6f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_add
import Theorems.hex_3c.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_of_homog
import Theorems.hex_1e.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
theorem _root_.solution (y : (Σ k, ι k) → Ω) (m : K → ℕ) (q : MRing ι) :
    aeval y (i2comp m q) = coeff (Finsupp.equivFunOnFinite.symm m) (mConeMap y q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [mConeMap_of_homog y (isMultiHomog_monomial μ c), i2comp_of_homog (isMultiHomog_monomial μ c),
      coeff_C_mul, coeff_monomial]
    by_cases h : (fun k => ∑ i, μ ⟨k, i⟩) = m
    · rw [if_pos h, if_pos (by rw [h]), mul_one]
    · rw [if_neg h, if_neg (fun h' => h (Finsupp.equivFunOnFinite.symm.injective h')), mul_zero, map_zero]
  | add p q hp hq => rw [i2comp_add, map_add, hp, hq, map_add, coeff_add]
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
