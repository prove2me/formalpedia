-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_segre_pos_of_isFieldIntersection_50bdbcef1e54
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:14:55.72024+00:00
-- url     : https://prove2.me/submissions/9f9d88cd-086f-408b-8413-55f18a8f51ef

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_8d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreDivisor
import Definitions.hex_f6.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Positivity
import Theorems.hex_bd.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Targets_exists_isChart_of_isProjVarF_b1a8c5e53cd3
import Theorems.hex_3e.hex_20.Thm_P2M_GroundTheory_Heights__Heights_Targets_cycEval_ratDiv_one_pos_2aa5efa85a36
import Theorems.hex_e4.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Targets_ptDeg_pos_e5f3cd81c665
import Theorems.hex_22.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Targets_const_one_eq_snoc_98a1a8f736aa
import Theorems.hex_c0.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_one
import Theorems.hex_75.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isProjVarF_of_mem_divSupp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w
variable {K : Type u} [Fintype K] {ι : K → Type v} [∀ k, Fintype (ι k)] {F : Type w} [Field F]
namespace GroundTheory.Heights₂.Heights.Targets
theorem _root_.solution (hS : SegreDivisor.Statement.{u, v, w})
    {I : IFamily F ι} (hI : IsFieldIntersection I) :
    ∀ (n : ℕ) (V : Ideal (MRingOver F ι)), IsProjVarF V n → 0 < I V n (fun _ _ => 1) := by
  intro n
  induction n with
  | zero =>
    intro V hV
    obtain ⟨i, hi⟩ := exists_isChart_of_isProjVarF hV
    rw [hI.1 V _ i hV hi]
    exact_mod_cast ptDeg_pos hV hi
  | succ n ih =>
    intro V hV
    obtain ⟨f, hf, hfV, hne⟩ := hS K ι F V n hV
    have hsec : IsRatSection V (fun _ => 1) f 1 :=
      ⟨_, 0, hf, isMultiHomog_one, hfV,
        fun h => hV.1.1.ne_top ((Ideal.eq_top_iff_one V).mpr h), fun k => by simp⟩
    rw [const_one_eq_snoc, hI.2 V n _ _ f 1 hV hsec]
    exact cycEval_ratDiv_one_pos _ _ _ hne fun W hW =>
      ih W (isProjVarF_of_mem_divSupp hV hf hfV hW)
end GroundTheory.Heights₂.Heights.Targets
