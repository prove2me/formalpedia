-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.LvBd.psh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:13:43.691807+00:00
-- url     : https://prove2.me/submissions/43800f13-90c8-4e13-a6e2-187bb5ca6c83

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Theorems.hex_45.hex_4b.Thm_GlobalTheory_Mean4O_InterpFam_twice_differentiable_of_potential
import Theorems.hex_b6.hex_0b.Thm_GlobalTheory_Mean4O_InterpFam_lv_add
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_Mean4O_InterpFam_lv_rsmul
import Theorems.hex_cf.hex_39.Thm_GlobalTheory_Mean4O_InterpFam_isPsh_of_lv
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul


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
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.Mean4O.InterpFam
namespace LvBd
theorem _root_.solution {Om P : LocPot X} {K : ℝ} (h : LvBd A Om K P) (hOm : IsPotential A Om) (hP : IsPotential A P) :
    IsPsh A (Om.rsmul K + P) ∧ IsPsh A (Om.rsmul K + P.rsmul (-1)) := by
  have hK := isPotentialRsmul A K _ hOm
  have hN := isPotentialRsmul A (-1) _ hP
  refine ⟨isPsh_of_lv (isPotentialAdd A _ _ hK hP) fun j y hy w => ?_,
    isPsh_of_lv (isPotentialAdd A _ _ hK hN) fun j y hy w => ?_⟩
  · rw [lv_add (twice_differentiable_of_potential hK hy) (twice_differentiable_of_potential hP hy), lv_rsmul (twice_differentiable_of_potential hOm hy)]
    linarith [(abs_le.1 (h j y hy w)).1]
  · rw [lv_add (twice_differentiable_of_potential hK hy) (twice_differentiable_of_potential hN hy), lv_rsmul (twice_differentiable_of_potential hOm hy), lv_rsmul (twice_differentiable_of_potential hP hy)]
    linarith [(abs_le.1 (h j y hy w)).2]
end LvBd
end GlobalTheory.Mean4O.InterpFam
