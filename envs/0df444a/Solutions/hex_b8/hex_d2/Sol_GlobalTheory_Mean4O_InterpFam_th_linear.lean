-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.th_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:13:46.195835+00:00
-- url     : https://prove2.me/submissions/8976fd1d-8b29-48ef-a9c8-3be837890be4

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Theorems.hex_45.hex_4b.Thm_GlobalTheory_Mean4O_InterpFam_twice_differentiable_of_potential
import Theorems.hex_b6.hex_0b.Thm_GlobalTheory_Mean4O_InterpFam_lv_add
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_Mean4O_InterpFam_lv_rsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
namespace GlobalTheory.Mean4O.InterpFam
theorem _root_.solution {D : D7} {Y : ShimX D.what₂.Tau} (T : Real0 Y) (c : Y.Comp) (σ : Fin ((T.M c).n + 1))
    (j : Fin ((T.M c).A σ).n) (y : Fin (dimY Y) → ℂ) (hy : y ∈ (((T.M c).A σ).chart j).target)
    (w : Fin (dimY Y) → ℂ) : IsLinearMap ℝ fun u => leviAt ((T.M c).A σ) ((T.F c).th u σ) j y w := by
  have hc := fun v => twice_differentiable_of_potential ((T.K 2 c).firstChern_isPotential v σ) hy
  refine ⟨fun u v => ?_, fun t v => ?_⟩
  · rw [← T.c1_L 2 c _ σ j y hy, map_add, (T.K 2 c).isOneCochain_add _ _ σ j y hy, lv_add (hc _) (hc _),
      T.c1_L 2 c _ σ j y hy, T.c1_L 2 c _ σ j y hy]
  · rw [← T.c1_L 2 c _ σ j y hy, map_smul, (T.K 2 c).firstChern_smul_leviEq _ _ σ j y hy, lv_rsmul (hc _),
      T.c1_L 2 c _ σ j y hy, smul_eq_mul]
end GlobalTheory.Mean4O.InterpFam
