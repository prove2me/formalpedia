-- Prove2me | solution 1 for PI.PoleLengthCount.good_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:26.55829+00:00
-- url     : https://prove2.me/submissions/34fa7140-ed5a-41bd-9855-a927f72740c9

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Theorems.hex_49.hex_3a.Thm_PI_HJP_H_mul
import Theorems.hex_a3.hex_2c.Thm_PI_HJP_sum_eq_degree
import Theorems.hex_82.hex_01.Thm_PI_PoleLengthCount_hasse_preserves_kernel
import Theorems.hex_2e.hex_06.Thm_PI_PoleLengthCount_le_ordA_smul_OsK
import Theorems.hex_91.hex_b9.Thm_PI_PoleLengthCount_le_ordA_sum
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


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
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
variable {Q}
namespace PI.PoleLengthCount
theorem _root_.solution (hC : Q.InCurve) {T : ℕ} {f : ↥(Frac0 X la G.w)} (hf : IntD G la (f : Lw X la G.w))
    {x : ↥(HK X la G.w wF)} (hx : GoodP Q T (fun _ => 0) x) : GoodP Q T (fun _ => 0) (f • x) := by
  choose g hg ho using hf
  have hP := hasse_preserves_kernel G la
  intro β hβ ζ
  rw [rD_eq G la β _ (hP β _ (f • x).2)]
  have e : (⟨_, hP β _ (f • x).2⟩ : ↥(HK X la G.w wF)) =
      ∑ q ∈ antidiagonal β, g q.1 • (⟨_, hP q.2 _ x.2⟩ : ↥(HK X la G.w wF)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    show PI.HJP.H X la G.w β ((f : Lw X la G.w) * (x : Lw X la G.w)) = _
    rw [PI.HJP.H_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Submodule.coe_smul]
    exact (congrArg (· * hasse X la G.w q.2 (x : Lw X la G.w)) (hg q.1)).symm
  rw [e, map_sum]
  refine le_ordA_sum Q hC ζ _ _ _ fun q hq => ?_
  rw [LinearMap.map_smul, ← algebraMap_smul (OsK X la G.w) (g q.1)]
  refine le_ordA_smul_OsK Q hC ζ _ (ho q.1 ζ) _ _ ?_
  have hq2 : (q.2.sum fun _ n => n) ≤ a0 D j T - 1 := by
    rw [mem_antidiagonal] at hq
    rw [PI.HJP.sum_eq_degree] at hβ ⊢
    have : Finsupp.degree β = Finsupp.degree q.1 + Finsupp.degree q.2 := by rw [← hq, map_add]
    omega
  have := hx q.2 hq2 ζ
  rwa [rD_eq G la q.2 x (hP q.2 _ x.2)] at this
end PI.PoleLengthCount
