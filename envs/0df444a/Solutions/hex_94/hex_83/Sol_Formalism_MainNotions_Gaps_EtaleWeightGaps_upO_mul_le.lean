-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.upO_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:24:11.31778+00:00
-- url     : https://prove2.me/submissions/8bd3f088-aafe-4958-bdf8-03c7a2489c46

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {X}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (A A' : Submodule (𝓞 B.KO) X.Forms) : upO X la N A * upO X la N A' ≤ upO X la N (A * A') := by
  unfold upO
  rw [Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, Submodule.mul_mem_mul ha hb, map_mul _ _ _⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
