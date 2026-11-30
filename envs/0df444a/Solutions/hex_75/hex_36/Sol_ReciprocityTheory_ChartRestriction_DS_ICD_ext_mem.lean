-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ICD.ext_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:25:10.25058+00:00
-- url     : https://prove2.me/submissions/5ab65987-0550-4ce7-a17f-98afce7c5322

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.ICD
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {C₁ : Submodule ℂ H₁} [C₁.HasOrthogonalProjection] {C₂ : Submodule ℂ H₂}
namespace ReciprocityTheory.ChartRestriction.DS.ICD
theorem _root_.solution (U : C₁ ≃ₗᵢ[ℂ] C₂) (v : H₁) : ext U v ∈ C₂ :=
  (U (C₁.orthogonalProjectionOnto v)).2
end ReciprocityTheory.ChartRestriction.DS.ICD
