-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.wwc_oneS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:37:02.093712+00:00
-- url     : https://prove2.me/submissions/28c05c5b-9817-498b-a6d5-a06f0814ff9b

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_ab.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_mlat_eq_span
import Theorems.hex_f5.hex_ed.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_wwc_sWS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {K : Type} [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O) {Sg : ∀ j, WeightFamilies.Wt D j → Prop}
  (hadd : ∀ j w w', Sg j w → Sg j w' → Sg j (wadd w w')) (P : ModuliIntegralCharts.Prov D) {j : ℕ} (dat : P.Dat)
  (h1 : j < D.R.m → P.rk dat = D.R.r) (h2 : j < D.R.m → P.jj dat = (D.R.sigW j).1)
  (hPt : ∀ p, Nonempty ((P.loc dat p).Pt (P.loc dat p).YY))
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution {w : WeightFamilies.Wt D j} (h : Sg j w) :
    (pjS e Sg hadd P j dat h1 h2 hPt).WWc (sWS K w) w = Submodule.span (𝓞 K) (Set.range fun _ : Fin 1 => oneS e h) := by
  rw [Set.range_const, wwc_sWS, mlat_eq_span]
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
