-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.opConv_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:30:26.914068+00:00
-- url     : https://prove2.me/submissions/6f727317-5732-4ac2-bb16-c5ccb052a06e

import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA
import Theorems.hex_3f.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_arb_rep_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_429215aeaf_15
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (w : H) {α : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hα : Continuous α) (hαc : HasCompactSupport α) (γ : Formalism.REAL.UJ ε) :
    σ (Formalism.MainNotions.S.umat γ) (opConv ε σ α w) =
      ∫ y, α (Formalism.MainNotions.S.umat (γ⁻¹ * y)) • σ (Formalism.MainNotions.S.umat y) w ∂(Formalism.REAL.muG ε) := by
  unfold opConv
  rw [← ContinuousLinearMap.integral_comp_comm _ (arb_integrable hσ w hα hαc)]
  calc ∫ y, σ (Formalism.MainNotions.S.umat γ) (α (Formalism.MainNotions.S.umat y) • σ (Formalism.MainNotions.S.umat y) w) ∂(Formalism.REAL.muG ε)
      = ∫ y, (fun z : Formalism.REAL.UJ ε => α (Formalism.MainNotions.S.umat (γ⁻¹ * z)) • σ (Formalism.MainNotions.S.umat z) w) (γ * y)
          ∂(Formalism.REAL.muG ε) := by
        congr 1
        funext y
        show _ = α (Formalism.MainNotions.S.umat (γ⁻¹ * (γ * y))) • σ (Formalism.MainNotions.S.umat (γ * y)) w
        rw [inv_mul_cancel_left, map_smul, arb_rep_mul hσ]
    _ = _ := integral_mul_left_eq_self
          (fun z : Formalism.REAL.UJ ε => α (Formalism.MainNotions.S.umat (γ⁻¹ * z)) • σ (Formalism.MainNotions.S.umat z) w) γ
end ReciprocityTheory.ChartRestriction.DS
