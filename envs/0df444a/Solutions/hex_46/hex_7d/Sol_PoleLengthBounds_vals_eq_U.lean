-- Prove2me | solution 1 for PoleLengthBounds.vals_eq_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:21.287236+00:00
-- url     : https://prove2.me/submissions/08854783-adcc-43d6-bc12-0d6aa8b78047

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_d9.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenPiU
import Definitions.hex_c0.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_FkFilt
import Definitions.hex_e8.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGenerators
import Definitions.hex_bc.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanLeBound
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_97.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
namespace PoleLengthBounds
theorem _root_.solution (hTH : TaylorHasse) (k : ℕ) (x : ↥(HK X la G.w wF)) (cf : (Fin (WeightFamilies.dimY D j) → ℕ) → ↥(HK X la G.w wF))
    (hx : x - ∑ α ∈ mon D j k, ym G la α • cf α ∈ JK G la (k + 1)) :
    vals G la k x = Uk G la k (fun a => toA0K X la G.w wF (cf a)) := by
  funext p
  rw [vals_apply]
  show _ = if h : p.2 ∈ mon D j k then _ else _
  split_ifs with h
  · exact hTH G la k x cf hx p.1 p.2 h (hasse_mem_HK G la _ x)
  · rfl
end PoleLengthBounds
