-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annNorm_frobCirc_sub_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:41:25.593761+00:00
-- url     : https://prove2.me/submissions/d76adb92-4811-4df2-b853-9699e4c9f0a6

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Theorems.hex_4e.hex_83.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_frobCirc
import Theorems.hex_09.hex_24.Thm_GroundTheory_PAdicHodge_WAFrac_frobCirc_bcrisToAnn
import Theorems.hex_98.hex_1c.Thm_GroundTheory_PAdicHodge_WAFrac_resCirc_bcrisToAnn
import Theorems.hex_f4.hex_cf.Thm_GroundTheory_PAdicHodge_WAFrac_frobCirc_tTilde
import Theorems.hex_d3.hex_71.Thm_GroundTheory_PAdicHodge_WAFrac_resCirc_tTilde
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_c2.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_mul
import Theorems.hex_df.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_nonneg
import Theorems.hex_b0.hex_13.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_zero
import Theorems.hex_d0.hex_0d.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_bcrisToAnn_pos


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable (p) (ρ1 : Set.Ioo (0 : ℝ) 1)
variable {p}
variable (hσ : (p : ℝ)⁻¹ ≤ ((inRad p ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ))
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 1600000
include hε hζ
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {a b : BCrisPlus ℂ_[p] p} (hb : b ≠ 0)
    (hφ : phiPlus ℂ_[p] p a * b = (p : BCrisPlus ℂ_[p] p) * a * phiPlus ℂ_[p] p b) {m : ℕ}
    {Y : (𝓣).Ann ρ1 (inRad p ρ1)}
    (hY : Y * bcrisToAnn hσ b = (𝓣).toAnn ρ1 (inRad p ρ1) (tTildeExt p ε ρ1) ^ m * bcrisToAnn hσ a) :
    (𝓣).annNorm (circ p ρ1) (topRad (circ p ρ1)) (circRad p ρ1)
      (frobCirc p ρ1 Y - (p : (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1))) ^ (m + 1) * resCirc p ρ1 Y) = 0 := by
  set hσ' := inv_p_le_circ ρ1 hσ
  set D := frobCirc p ρ1 Y - (p : (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1))) ^ (m + 1) * resCirc p ρ1 Y
  set t' := (𝓣).toAnn (circ p ρ1) (topRad (circ p ρ1)) (tTildeExt p ε (circ p ρ1))
  have h1 : frobCirc p ρ1 Y * bcrisToAnn hσ' (phiPlus ℂ_[p] p b) =
      ((p : (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1))) * t') ^ m * bcrisToAnn hσ' (phiPlus ℂ_[p] p a) := by
    rw [← frobCirc_bcrisToAnn ρ1 hσ, ← frobCirc_bcrisToAnn ρ1 hσ, ← map_mul, hY, map_mul, map_pow,
      frobCirc_tTilde ρ1 hε hζ]
  have h2 : resCirc p ρ1 Y * bcrisToAnn hσ' b = t' ^ m * bcrisToAnn hσ' a := by
    rw [← resCirc_bcrisToAnn ρ1 hσ, ← resCirc_bcrisToAnn ρ1 hσ, ← map_mul, hY, map_mul, map_pow,
      resCirc_tTilde ρ1 hε hζ]
  have h3 : bcrisToAnn hσ' (phiPlus ℂ_[p] p a) * bcrisToAnn hσ' b =
      (p : (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1))) * bcrisToAnn hσ' a * bcrisToAnn hσ' (phiPlus ℂ_[p] p b) := by
    rw [← map_mul, hφ, map_mul, map_mul, map_natCast]
  have key : D * bcrisToAnn hσ' (phiPlus ℂ_[p] p b) * bcrisToAnn hσ' b = 0 := by
    have e : D * bcrisToAnn hσ' (phiPlus ℂ_[p] p b) * bcrisToAnn hσ' b =
        (frobCirc p ρ1 Y * bcrisToAnn hσ' (phiPlus ℂ_[p] p b)) * bcrisToAnn hσ' b -
          (p : (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1))) ^ (m + 1) * (resCirc p ρ1 Y * bcrisToAnn hσ' b) *
            bcrisToAnn hσ' (phiPlus ℂ_[p] p b) := by ring
    rw [e, h1, h2]
    linear_combination ((p : (𝓣).Ann (circ p ρ1) (topRad (circ p ρ1))) ^ m * t' ^ m) * h3
  have hpos1 : 0 < (𝓣).annNorm (circ p ρ1) (topRad (circ p ρ1)) (circRad p ρ1) (bcrisToAnn hσ' (phiPlus ℂ_[p] p b)) := by
    rw [← frobCirc_bcrisToAnn ρ1 hσ, annNorm_frobCirc]
    exact pow_pos (annNorm_bcrisToAnn_pos hσ hb _) p
  have hpos2 : 0 < (𝓣).annNorm (circ p ρ1) (topRad (circ p ρ1)) (circRad p ρ1) (bcrisToAnn hσ' b) :=
    annNorm_bcrisToAnn_pos hσ' hb _
  have h0 := congrArg ((𝓣).annNorm (circ p ρ1) (topRad (circ p ρ1)) (circRad p ρ1)) key
  rw [(𝓣).annNorm_mul, (𝓣).annNorm_mul, (𝓣).annNorm_zero] at h0
  have hD0 := (𝓣).annNorm_nonneg (circRad p ρ1) D
  by_contra hne
  have hDpos : 0 < (𝓣).annNorm (circ p ρ1) (topRad (circ p ρ1)) (circRad p ρ1) D :=
    lt_of_le_of_ne hD0 (Ne.symm hne)
  have := mul_pos (mul_pos hDpos hpos1) hpos2
  linarith
end GroundTheory.PAdicHodge.WAFrac
