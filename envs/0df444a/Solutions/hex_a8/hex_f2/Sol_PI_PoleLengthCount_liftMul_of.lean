-- Prove2me | solution 1 for PI.PoleLengthCount.liftMul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:42:22.554718+00:00
-- url     : https://prove2.me/submissions/aef01e4d-5097-4729-b30e-7033aca88c4f

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Theorems.hex_57.hex_2f.Thm_PI_PoleLengthCount_intD_yPow
import Theorems.hex_48.hex_5d.Thm_PI_PoleLengthCount_good_mul
import Theorems.hex_1e.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toWK_eq_zero_iff
import Theorems.hex_43.hex_1c.Thm_PI_PoleLengthCount_good_of_mem_AAp
import Theorems.hex_82.hex_01.Thm_PI_PoleLengthCount_hasse_preserves_kernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (T : ℕ) (hC : Q.InCurve)
    (h3 : UnitCols G la) : LiftMul G la Q T := by
  obtain ⟨u, hu, -, ho⟩ := h3
  intro x α hx
  by_cases ha : 0 < a0 D j T
  · have hg := good_of_mem_AAp hC ha hx x rfl
    have hg' := good_mul hC (intD_yPow (Q := Q) hC u hu ho α) hg
    have hP := hasse_preserves_kernel G la
    refine Submodule.subset_span ⟨yPow X la G.w α • x, ⟨fun β _ => hP β _ (yPow X la G.w α • x).2, fun β hβ ζ => ?_⟩, rfl⟩
    have := hg' β hβ ζ
    rwa [rD_eq G la β _ (hP β _ (yPow X la G.w α • x).2)] at this
  · have h0 : ∀ y : ↥(HK X la G.w wF), toWK X la G.w wF (a0 D j T) y = 0 := fun y => by
      rw [toWK_eq_zero_iff, show a0 D j T = 0 by omega, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact Submodule.mem_top
    rw [h0]
    exact Submodule.zero_mem _
end PI.PoleLengthCount
