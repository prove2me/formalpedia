-- Prove2me | solution 1 for GlobalTheory.ClosedSubgroupCovol.measure_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:20:23.958404+00:00
-- url     : https://prove2.me/submissions/fccbf2ee-1785-4896-8e1d-9135584bed7f

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_66.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFundamentalDomainSmulIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.ClosedSubgroupCovol
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K]
  [BorelSpace K] (Γ : Subgroup K) (μ : Measure K)
omit [IsTopologicalGroup K] [BorelSpace K]
namespace GlobalTheory.ClosedSubgroupCovol
theorem _root_.solution [Countable Γ] [μ.IsHaarMeasure] {s : Set K}
    (hs : IsFundamentalDomain Γ s μ) : μ s ≠ 0 :=
  hs.measure_ne_zero (NeZero.ne μ)
end GlobalTheory.ClosedSubgroupCovol
