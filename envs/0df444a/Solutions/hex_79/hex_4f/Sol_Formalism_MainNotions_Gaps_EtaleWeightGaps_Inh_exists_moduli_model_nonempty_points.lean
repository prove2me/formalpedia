-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.exists_moduli_model_nonempty_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:30:58.595497+00:00
-- url     : https://prove2.me/submissions/2181c5fa-84fb-48a2-8140-baf55e1ca5f7

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_ee.hex_81.Thm_Formalism_MainNotions_DIV_Inh_HasDat_of_full
import Theorems.hex_50.hex_d6.Thm_Formalism_MainNotions_DIV_Inh_nonempty_coefficient_field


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
open Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (D : D7) : ∃ P : ModuliIntegralCharts.Prov D, (∀ j, 1 ≤ j → j ≤ D.R.m → HasDat P j) ∧
    ∀ (d : P.Dat) (p : ℕ), Nonempty ((P.loc d p).Pt (P.loc d p).YY) := by
  let P : ModuliIntegralCharts.Prov D := provDegenerate D {x : ℕ × ℕ // 1 ≤ x.2 ∧ x.2 + 1 ≤ x.1} (fun x => x.1.1) (fun x => x.1.2) (fun x => x.2)
      (fun _ p => mpTrivialAb D p (nonempty_coefficient_field p).some)
  have hfull : ∀ r j, 1 ≤ j → j + 1 ≤ r → ∃ w : P.Dat, P.rk w = r ∧ P.jj w = j :=
    fun r j h1 h2 => ⟨⟨(r, j), h1, h2⟩, rfl, rfl⟩
  exact ⟨P, fun j h1 _ => HasDat_of_full P hfull j h1, fun _ _ => ⟨()⟩⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
