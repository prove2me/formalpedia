-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_continuousOn_levi_of_contDiffOn_309f90ebce93
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:21:04.56546+00:00
-- url     : https://prove2.me/submissions/d1060934-a940-4bd7-908a-57a724b09868

import Mathlib
import Definitions.hex_7e.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StAPrimeChartLeviLocal
import Definitions.hex_97.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StChartVelLift
import Definitions.hex_17.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLevi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm (levi)
open scoped ContDiff
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
theorem _root_.solution {n : ℕ} {f : (Fin n → ℂ) → ℝ} {W : Set (Fin n → ℂ)} (hW : IsOpen W)
    (hf : ContDiffOn ℝ 2 f W) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → ℂ) => levi f p.1 p.2) (W ×ˢ Set.univ) := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) W := hf.fderiv_of_isOpen hW (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) W := h1.continuousOn_fderiv_of_isOpen hW le_rfl
  have hH : ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → ℂ) => fderiv ℝ (fderiv ℝ f) p.1) (W ×ˢ Set.univ) :=
    h2.comp continuousOn_fst fun p hp => hp.1
  have hI : ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → ℂ) => Complex.I • p.2) (W ×ˢ Set.univ) :=
    continuousOn_snd.const_smul Complex.I
  unfold levi
  exact (((hH.clm_apply continuousOn_snd).clm_apply continuousOn_snd).add
    ((hH.clm_apply hI).clm_apply hI)).div_const 4
end GroundTheory.Heights₂.Heights.LowerBoundFree
