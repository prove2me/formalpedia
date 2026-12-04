-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.mlat_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:04:15.503415+00:00
-- url     : https://prove2.me/submissions/254e2ce6-ac32-41a9-93e6-ed0129f5957e

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_03.hex_72.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_oneS_mem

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
variable (D : D7) (K : Type) [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O)
  (Sg : ∀ j, WeightFamilies.Wt D j → Prop)
variable {D K Sg}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution {j : ℕ} {w : WeightFamilies.Wt D j} (h : Sg j w) :
    (provS D K e Sg).Mlat j w = Submodule.span (𝓞 K) {oneS e h} := by
  refine le_antisymm (fun F hF => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 (oneS_mem e h))
  obtain ⟨r, hr⟩ := (mem_mlatS K F).1 hF
  refine Submodule.mem_span_singleton.2 ⟨r, Subtype.ext ?_⟩
  change (r • (1 : K)) = (F : K)
  rw [← hr, Algebra.smul_def, mul_one]
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
