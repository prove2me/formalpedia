-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.green_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:46:35.543366+00:00
-- url     : https://prove2.me/submissions/2608e0ad-c3e8-4c28-999d-215366245f80

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_7c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BdryIsAnalyticSubsetInteriorEmpty
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHoldsStatement
import Definitions.hex_c4.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSectionStatement
import Definitions.hex_ac.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSnc
import Theorems.hex_11.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_secNorm_6443d14f47d2
import Theorems.hex_0e.hex_68.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_le_one_53bce52823b9
import Theorems.hex_27.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_nonneg_14a1841f4796
import Theorems.hex_36.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_one_eq_ba2fcb39a08a
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit (UIData KaehlerForm TailLogBound greenEp secNorm potForm
  mixedForms restForms restrictForms curForms IsSmoothPotForm IsBoundedPotForm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (L' : LocPot X) (v : X → X → ℂ)
    {r : ℕ} (m : Fin r → ℕ) (W : Fin r → Set X) (hL' : IsPotential A L') (hv : IsSection A L' v)
    (hsnc : IsSNC A L' v m W) (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i))
    (hψ : ∀ i, IsPsh A (Φ i)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (greenEp L' v ε) (maMeasure A Φ) ∧
      ∫ y, greenEp L' v ε y ∂maMeasure A Φ = mInt A Φ (greenEp L' v ε) := by
  obtain ⟨_, hμ⟩ := maMeasure_thm A Φ hΦ hψ
  have hN : Continuous (secNorm L' v) :=
    GroundTheory.Heights₂.Heights.AnalyticLimit.continuous_secNorm A L' v hL' hv
  have hmeas : Measurable (greenEp L' v ε) :=
    ((hN.measurable.pow_const 2).const_div ε |>.const_add 1).log
  have hlogN : Integrable (logNormSec L' v) (maMeasure A Φ) :=
    ((hμ _ hN.measurable.log).1).1 (logNormIntegrable A L' v m W hL' hv hsnc Φ hΦ)
  have hc : Continuous fun x => Real.log (secNorm L' v x ^ 2 + 1) :=
    ((hN.pow 2).add continuous_const).log fun x =>
      (by positivity : (0 : ℝ) < secNorm L' v x ^ 2 + 1).ne'
  have hh : Integrable (fun x => Real.log (secNorm L' v x ^ 2 + 1)) (maMeasure A Φ) :=
    ((hμ _ hc.measurable).1).1 (mIntegrableCont A Φ hΦ _ hc)
  have hG1 : Integrable (greenEp L' v 1) (maMeasure A Φ) := by
    rw [show greenEp L' v 1 = fun x =>
        Real.log (secNorm L' v x ^ 2 + 1) - 2 * logNormSec L' v x from
      funext (GroundTheory.Heights₂.Heights.AnalyticLimit.greenEp_one_eq L' v)]
    exact hh.sub (hlogN.const_mul 2)
  have hint : Integrable (greenEp L' v ε) (maMeasure A Φ) :=
    hG1.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (GroundTheory.Heights₂.Heights.AnalyticLimit.greenEp_nonneg L' v hε.le x)]
      exact GroundTheory.Heights₂.Heights.AnalyticLimit.greenEp_le_one L' v hε.le hε1 x)
  exact ⟨hint, ((hμ _ hmeas).2 (((hμ _ hmeas).1).2 hint)).symm⟩
end GlobalTheory.CompanionTheory.Ar.Giv
