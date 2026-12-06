-- Prove2me | solution 1 for GlobalTheory.Survey.NumericBoundConstants.page_bound_le_of_constants
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:38:06.397967+00:00
-- url     : https://prove2.me/submissions/432bc965-e187-4172-b4fe-ec3d2987ae98

import Mathlib
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
import Theorems.hex_a1.hex_e8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_lift_index_pow_four_le_degree
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_Survey_NumericBoundConstants_numeric_bounds_constants_pow_twelve
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
variable {D : D7} {L : SizeData₂ D}
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
end
end
section
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
variable {D : D7} {L : SizeData₂ D}
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
end
end
section
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
variable {D : D7} {L : SizeData₂ D}
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
end
end
section
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
variable {D : D7} {L : SizeData₂ D}
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
end
end
section
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
variable {D : D7} {L : SizeData₂ D}
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
theorem solution {large₂ : SizeData₂ D} {K : KAdm} {H : KHyp} {Ch Ah Cq Aq C2 A2 CR : ℝ} {nW : ℕ}
    (hPg : PageAt large₂ C2 A2) (ht : TieC K H Ch Ah Cq Aq C2 A2 CR) (hd : DomAt D large₂ j nW H.C1) :
    flipOneThree D nW ≤ WeightFamilies.PPv D large₂ C2 A2 := by
  rw [ht.1] at hd
  have hA : 12 ≤ A2 := ht.2.2.2.2.2.2.2.1
  have hC : 1000 ≤ C2 := hd.1
  have hZe : Zb D large₂ = zBase large₂ := rfl
  have hZ0 : 1000 ≤ zBase large₂ := by
    rw [← hZe]
    exact hC.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans hd.2.1)
  have hn : (nW : ℝ) ≤ C2 * zBase large₂ ^ 4 := by
    refine le_trans ?_ hd.2.2.2.2.2.2.2.2.1
    unfold sizeConstantAtParamsWeight
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  obtain ⟨a, b, c⟩ := numeric_bounds_constants_pow_twelve D.R.f D.R.m D.R.r nW (zBase large₂) C2 (by linarith [Num.Pm.two_le_f D])
    (by linarith [Num.Pm.two_le_m D]) (by linarith [Num.Pm.six_le_r D]) (Nat.cast_nonneg _) (lift_index_pow_four_le_degree hPg)
    (Num.Pm.fr_le_Z large₂) hZ0 (by linarith) hn
  have hP : C2 * zBase large₂ ^ 12 ≤ WeightFamilies.PPv D large₂ C2 A2 := by
    unfold WeightFamilies.PPv
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hA)
  exact max_le (a.trans hP) (max_le (b.trans hP) (c.trans hP))
