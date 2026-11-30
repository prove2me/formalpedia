-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.isPosPot_pull_of_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:54:00.174648+00:00
-- url     : https://prove2.me/submissions/9667302c-395c-40b7-98ee-71d5af84bd0a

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
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPsh_congr
import Theorems.hex_7f.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPosPot_of_lt
import Theorems.hex_bd.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPsh_pull
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_9f.hex_79.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_congr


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
theorem _root_.solution {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {A : FinHolAtlas e X} {A' : FinHolAtlas e' X'} {h : X' → X} (hh : HoloMap A' A h)
    (Θ P : LocPot X) (hΘ : IsPotential A Θ) (hP : IsPotential A P)
    (hΘ' : IsPosPot A' (Θ.pullback h hh.1)) (hsub : ∀ x, P.U x ⊆ Θ.U x)
    (hpsh : IsPsh A (P + Θ.rsmul (-(1 / 2)))) : IsPosPot A' (P.pullback h hh.1) := by
  have hQ : IsPotential A (P + Θ.rsmul (-(1 / 2))) :=
    isPotentialAdd A _ _ hP (isPotentialRsmul A _ _ hΘ)
  have hQ' := isPotentialPullback A A' h hh _ hQ
  have hΘp := isPotentialPullback A A' h hh _ hΘ
  have hQpsh := isPsh_pull hh hQ hpsh
  refine isPosPot_of_lt A' (Θ.pullback h hh.1) ((P + Θ.rsmul (-(1 / 2))).pullback h hh.1)
    (fun _ => 0) hΘp hΘ' hQ' (fun _ => contDiffOn_const) 0 (1 / 2) (by norm_num) ?_ _ ?_ ?_
  · refine isPsh_congr A' (P := (P + Θ.rsmul (-(1 / 2))).pullback h hh.1)
      (fun x z hz => hz.1.1) (fun x z => ?_) hQpsh
    show _ + 0 + 0 * _ = _
    ring
  · intro x z hz
    exact ⟨⟨hz, hsub _ hz⟩, hsub _ hz⟩
  · intro x z
    show P.φ (h x) (h z) = (P.φ (h x) (h z) + -(1 / 2) * Θ.φ (h x) (h z)) + 0 +
      1 / 2 * Θ.φ (h x) (h z)
    ring
end GlobalTheory.CompanionTheory.Ar.Giv
