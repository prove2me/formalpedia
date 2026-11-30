-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_greenEp_eq_split_fb9533449c6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:06:07.239132+00:00
-- url     : https://prove2.me/submissions/3fa14a20-38f2-4d0c-a4d7-c10cafa5004c

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_e9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepA
import Theorems.hex_d0.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isAnalyticSubset_secZero_352041844e62
import Theorems.hex_de.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_interior_secZero_e428ab02d4ba
import Theorems.hex_af.hex_10.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_eq_split_e77dc5302f72
import Theorems.hex_d7.hex_7b.Thm_ReciprocityTheory_AnForm_M_mIntCongrNull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsSNC mInt MIntegrable logNormSec)
noncomputable section
variable {e : ℕ} {W : Type} [TopologicalSpace W] {A : FinHolAtlas e W} {L : LocPot W}
  {s : W → W → ℂ}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {r : ℕ} {m : Fin r → ℕ} {Δ : Fin r → Set W} (hs : IsSection A L s)
    (hsnc : IsSNC A L s m Δ) {ε : ℝ} (hε : 0 < ε) (Φ : Fin e → LocPot W) :
    mInt A Φ (greenEp L s ε) = mInt A Φ (greenSplit L s ε) :=
  ReciprocityTheory.AnForm.M.mIntCongrNull A Φ (secZero L s) (isAnalyticSubset_secZero hs)
    (interior_secZero hs hsnc) _ _ fun _ hx => greenEp_eq_split hε hx
end GroundTheory.Heights₂.Heights.AnalyticLimit
