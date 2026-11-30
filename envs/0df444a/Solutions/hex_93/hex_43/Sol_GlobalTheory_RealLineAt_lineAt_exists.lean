-- Prove2me | solution 1 for GlobalTheory.RealLineAt.lineAt_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:47:58.627131+00:00
-- url     : https://prove2.me/submissions/12dd9715-520d-406f-9266-048b085f9253

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart
import Theorems.hex_dc.hex_ac.Thm_GlobalTheory_RealLineAt_continuous_ray

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RealLineAt
namespace GlobalTheory.RealLineAt
theorem _root_.solution (D : D7) : LineAtExists D := by
  intro θ hθ m n τ z
  obtain ⟨σ, hσ⟩ := exists_inverse_chart hθ
  let L : ℝ →+ Mx D m n :=
    { toFun := fun t => Matrix.of fun i j => σ (ray τ (z i j) t)
      map_zero' := by
        funext i j
        show σ (ray τ (z i j) 0) = 0
        rw [(ray τ (z i j)).map_zero, σ.map_zero]
      map_add' := fun s t => by
        funext i j
        show σ (ray τ (z i j) (s + t)) = σ (ray τ (z i j) s) + σ (ray τ (z i j) t)
        rw [(ray τ (z i j)).map_add, σ.map_add] }
  refine ⟨L, ?_, fun t => ?_, fun t τ' => ?_⟩
  · exact continuous_pi fun i => continuous_pi fun j => hσ.cont.comp (continuous_ray τ (z i j))
  · funext i j
    exact hσ.fin _
  · funext i j
    refine (hσ.comp (ray τ (z i j) t) τ').trans ?_
    by_cases h : τ' = τ
    · rw [if_pos h]
      exact if_pos h
    · rw [if_neg h]
      exact if_neg h
end GlobalTheory.RealLineAt
