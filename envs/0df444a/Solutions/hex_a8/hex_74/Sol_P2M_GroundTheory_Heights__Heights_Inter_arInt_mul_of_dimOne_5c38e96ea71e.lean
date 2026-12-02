-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_arInt_mul_of_dimOne_5c38e96ea71e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:49:35.571392+00:00
-- url     : https://prove2.me/submissions/fe8cf59f-d21e-4b43-8128-6318234a1f5c

import Mathlib
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_1b.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogTwoXc
import Definitions.hex_af.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_MultAtHorizontalEqZero
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Theorems.hex_9e.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_eval_ne_zero_of_dimOne_f8457492f4a3
import Theorems.hex_7f.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_add_of_dimOne_cd9bf8d25634

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter
theorem _root_.solution (h0 : ArithVarZeroStatement) (hFF : FibreFiniteStatement)
    {P : Ideal (MRing ι)} (hP : IsArithVar P 1) {A B : HermLine ι} {s t : MRing ι}
    (hs : IsSectionOn P A s) (ht : IsSectionOn P B t) :
    arInt P (s * t) (A.tensor B) (Fin.elim0 : Fin 0 → HermLine ι) =
      arInt P s A (Fin.elim0 : Fin 0 → HermLine ι) + arInt P t B (Fin.elim0 : Fin 0 → HermLine ι) := by
  unfold arInt
  refine ptsIntegral_add_of_dimOne hFF hP _ fun z hz => ?_
  have hs0 := eval_ne_zero_of_dimOne h0 hP hs hz
  have ht0 := eval_ne_zero_of_dimOne h0 hP ht hz
  have hA := A.pos z hz.1
  have hB := B.pos z hz.1
  unfold logNorm
  rw [show (A.tensor B).h z = A.h z * B.h z from rfl, map_mul, map_mul, norm_mul, mul_div_mul_comm]
  exact Real.log_mul (div_ne_zero (norm_ne_zero_iff.mpr hs0) hA.ne')
    (div_ne_zero (norm_ne_zero_iff.mpr ht0) hB.ne')
end GroundTheory.Heights₂.Heights.Inter
