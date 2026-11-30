-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoO_mem_of_upO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:48:51.844127+00:00
-- url     : https://prove2.me/submissions/f58fa4d0-adf2-4087-ae8e-d9f8d8bf0d12

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Theorems.hex_f5.hex_86.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_span_subtype_iff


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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (Ds : Submodule (𝓞 B.KO) (B.Cusp j (addL wF wL T))) (m : PtsG G la → ℕ)
    (h : ∀ F ∈ Ds, rhoO G la (embV X la G.N _ F) ∈ Q.AAp T m) (f : ↥(Vw X la G.N (addL wF wL T)))
    (hf : (f : Rp X la G.N) ∈ upO X la G.N (X.emb _ Ds)) : rhoO G la f ∈ Q.AAp T m := by
  have h1 : f ∈ Submodule.span (Op X la G.N) (embV X la G.N (addL wF wL T) '' (Ds : Set (B.Cusp j (addL wF wL T)))) := by
    rw [mem_span_subtype_iff (R := Op X la G.N) (Vw X la G.N (addL wF wL T))]
    refine Submodule.span_mono ?_ hf
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨embV X la G.N _ F, ⟨F, hF, rfl⟩, rfl⟩
  have h2 : Submodule.span (Op X la G.N) (embV X la G.N (addL wF wL T) '' (Ds : Set (B.Cusp j (addL wF wL T)))) ≤
      (Q.AAp T m).comap (rhoO G la) := by
    rw [Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    exact h F hF
  exact h2 h1
end Formalism.MainNotions.Gaps.EtaleWeightGaps
