-- Prove2me | solution 1 for PI.PoleLengthCount.rD_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:57:45.957577+00:00
-- url     : https://prove2.me/submissions/98af66c0-5573-4974-984e-8df78a7ed035

import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Theorems.hex_eb.hex_80.Thm_PI_PoleLengthCount_hasse_smul_Op
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
variable (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
namespace PI.PoleLengthCount
theorem _root_.solution (β : Idx D j G.N →₀ ℕ) (r : Op X la G.N) (x : ↥(HK X la G.w wF)) :
    rD G la β (algebraMap (Op X la G.N) (Kp X la G.N) r • x) =
      ∑ q ∈ antidiagonal β, hasseOp X la G.N q.1 r • rD G la q.2 x := by
  have hP := hasse_preserves_kernel G la
  rw [rD_eq G la β _ (hP β _ (algebraMap (Op X la G.N) (Kp X la G.N) r • x).2)]
  have e : (⟨_, hP β _ (algebraMap (Op X la G.N) (Kp X la G.N) r • x).2⟩ : ↥(HK X la G.w wF)) =
      ∑ q ∈ antidiagonal β, algebraMap (Op X la G.N) (Kp X la G.N) (hasseOp X la G.N q.1 r) •
        (⟨_, hP q.2 _ x.2⟩ : ↥(HK X la G.w wF)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hasse_smul_Op G la β r x
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.map_smul_of_tower, rD_eq G la q.2 x (hP q.2 _ x.2)]
  rfl
end PI.PoleLengthCount
