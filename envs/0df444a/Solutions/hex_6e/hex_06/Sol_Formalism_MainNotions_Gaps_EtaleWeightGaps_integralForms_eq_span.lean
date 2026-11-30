-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.integralForms_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:18:16.67814+00:00
-- url     : https://prove2.me/submissions/d40913f2-7619-4dce-97d2-9beff6827858

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Theorems.hex_44.hex_2c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_span_jW_inW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) (ka : WeightFamilies.Wt D j)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution : M1 X la N ka = Submodule.span (Op X la N) (Set.range fun F : B.Mlat j ka => embV X la N ka F) := by
  unfold M1 T0.MW
  rw [span_jW_inW X la N ka _ le_rfl]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨F, hF, rfl⟩, hf⟩
    exact ⟨⟨F, hF⟩, Subtype.ext hf.symm⟩
  · rintro ⟨F, rfl⟩
    exact ⟨_, ⟨F, F.2, rfl⟩, rfl⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
