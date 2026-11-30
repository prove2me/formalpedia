-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoO_embV_mem_AAp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:13:56.340567+00:00
-- url     : https://prove2.me/submissions/904f603b-214c-4985-92ea-98ad02dd9072

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Theorems.hex_29.hex_2f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_le_of_coe_le_toE
import Theorems.hex_45.hex_84.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_HK
import Theorems.hex_a9.hex_c9.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_integralClosure_dvr__404d3d4ef962
import Theorems.hex_d5.hex_d9.Thm_hasse_order_bound
import Theorems.hex_66.hex_a9.Thm_hasse_presentation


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
theorem _root_.solution (hC : Q.InCurve) (hT : Q.InTie S) (hw : ∀ k, G.w k ∈ X.WWc S.sW wL) (m : PtsG G la → ℕ)
    (f : B.Cusp j (addL wF wL T))
    (hf : ∀ ζ, ((((-(m ζ : ℤ) : ℤ)) : ℝ) : EReal) ≤ (ep (unifO X la G.N) ζ : EReal) *
      (X.vAt la (Q.y ζ) (X.inc _ f) - (T : EReal) * X.depth S.sW wL la (Q.y ζ))) :
    rhoO G la (embV X la G.N _ f) ∈ Q.AAp T m := by
  refine Submodule.subset_span ⟨toHK X la G.w wF T (embV X la G.N _ f), ⟨fun β _ => ?_, fun β hβ ζ => ?_⟩, rfl⟩
  · exact (mem_HK X la G.w).2 (hasse_presentation X la G.w wF β _
      ((mem_HK X la G.w).1 (toHK X la G.w wF T (embV X la G.N _ f)).2))
  · exact le_of_coe_le_toE ((hf ζ).trans (hasse_order_bound G la Q S T integralClosure_dvr' hC hT hw f β hβ _ ζ))
end Formalism.MainNotions.Gaps.EtaleWeightGaps
