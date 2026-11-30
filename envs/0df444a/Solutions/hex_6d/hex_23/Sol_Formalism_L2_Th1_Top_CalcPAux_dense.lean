-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcPAux.dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:16:16.855372+00:00
-- url     : https://prove2.me/submissions/b23ce707-819f-4d52-b923-6c84d5d1674f

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_Th1_Top_CalcPAux_em_prod
import Theorems.hex_0f.hex_31.Thm_Formalism_L2_Th1_Top_CalcPAux_em_mem
import Theorems.hex_5c.hex_9c.Thm_Formalism_L2_Th1_Top_CalcPAux_norm_of_unit
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.CalcPAux
variable {p : ℕ} [Fact p.Prime]
variable (dK : ℕ) (ι : ℂ ≃+* ℂ_[p])
variable {dK}
namespace Formalism.L2.Th1.Top.CalcPAux
theorem _root_.solution (hmod : dK % 4 = 3) (u : (OO ι hmod)ˣ) : (u : OO ι hmod) ∈ closure (Dn ι hmod) := by
  rw [closure_subtype, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨h1, h2⟩ := norm_of_unit ι hmod u
  have hm : (u : OO ι hmod).1 ∈ closure (Set.range (em dK ι)) := (u : OO ι hmod).2
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.1 hm (min ε 1) (lt_min hε one_pos)
  refine ⟨em dK ι a, ⟨⟨_, em_mem ι hmod a⟩, ⟨a, ?_, rfl⟩, rfl⟩, ha.trans_le (min_le_left _ _)⟩
  have hlt := ha.trans_le (min_le_right _ _)
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hlt
  have e1 : ‖(em dK ι a).1‖ = 1 := norm_one_of_close (by rw [norm_sub_rev]; exact hlt.1) h1
  have e2 : ‖(em dK ι a).2‖ = 1 := norm_one_of_close (by rw [norm_sub_rev]; exact hlt.2) h2
  intro hd
  have h3 : ‖((normInt dK a.1 a.2 : ℤ) : ℂ_[p])‖ < 1 := normZ_lt.2 hd
  rw [← em_prod ι hmod, norm_mul, e1, e2, one_mul] at h3
  exact lt_irrefl _ h3
end Formalism.L2.Th1.Top.CalcPAux
