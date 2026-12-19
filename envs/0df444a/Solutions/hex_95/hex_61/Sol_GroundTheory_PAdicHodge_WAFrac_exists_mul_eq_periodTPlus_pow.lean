-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_mul_eq_periodTPlus_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:31:23.772776+00:00
-- url     : https://prove2.me/submissions/d4f7cca8-ca8c-4983-87ef-36a21b1f5b72

import Mathlib
import Definitions.hex_a3.hex_9b.Def_GroundTheory_PAdicHodge_WAFracBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
import Theorems.hex_fe.hex_94.Thm_GroundTheory_PAdicHodge_WAFrac_exists_mul_eq_pow_of_isUnit
import Theorems.hex_34.hex_ac.Thm_GroundTheory_PAdicHodge_WAFrac_galB_algebraMap_eq_of_smul_eq
import Theorems.hex_d8.hex_8f.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_bCrisPlus_bCris_injective
import Theorems.hex_93.hex_c5.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_galB_eigen_of_finiteIndex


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution [FiniteDimensional ℚ_[p] K] (H : Subgroup Gal(PadicAlgCl p/K))
    [H.FiniteIndex] {b : BCrisPlus ℂ_[p] p} (hb0 : b ≠ 0)
    (hbH : ∀ σ ∈ H, ∃ q : ℚ_[p], σ • b = algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q * b) :
    ∃ (δ : BCrisPlus ℂ_[p] p) (M : ℕ), b * δ = periodTPlus hε ^ M := by
  have hinj : Function.Injective (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε)) :=
    algebraMap_bCrisPlus_bCris_injective hε hζ
  have hbu := isUnit_of_galB_eigen_of_finiteIndex hε hζ H
    (fun h => hb0 (hinj (by rw [h, map_zero])))
    (fun σ hσ => (hbH σ hσ).imp fun q hq => galB_algebraMap_eq_of_smul_eq hε σ hq)
  exact exists_mul_eq_pow_of_isUnit (R := BCrisPlus ℂ_[p] p) (S := BCris hε) (t := periodTPlus hε) hinj hbu
end GroundTheory.PAdicHodge.WAFrac
