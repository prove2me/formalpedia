-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.dvd_tTilde_of_isDenPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:41:37.101997+00:00
-- url     : https://prove2.me/submissions/ae093b35-19de-47be-8bf8-fd1d7f580a1c

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Theorems.hex_93.hex_6f.Thm_GroundTheory_PAdicHodge_WAFrac_ptRadBig
import Theorems.hex_55.hex_d2.Thm_GroundTheory_PAdicHodge_WAFrac_finiteIndex_ptStab
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_db.hex_45.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_eq_zero_iff
import Theorems.hex_4d.hex_9d.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_toAnn
import Theorems.hex_6f.hex_7d.Thm_GroundTheory_PAdicHodge_WAFrac_ptEval_tTilde_eq_zero_of_fixed
import Theorems.hex_05.hex_29.Thm_GroundTheory_PAdicHodge_WAPeriodT_ofRad_tTildeExt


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
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {a b : BCrisPlus ℂ_[p] p}
  (hrel : ∀ σ : Gal(PadicAlgCl p/K), σ • a * b - a * σ • b =
    algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε * σ • b * b)
set_option maxHeartbeats 3200000
include hrel
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution [FiniteDimensional ℚ_[p] K] (hb : b ≠ 0) {P : (𝓣).Pt}
    (hP : IsDenPt a b P) (hr : (p : ℝ)⁻¹ < (𝓣).ptRad P.1 ∧ (𝓣).ptRad P.1 < radTwo p) :
    (𝓣).ξAnn (ρ0 := radBig (p := p)) (σ0 := radSmall) P.1 ∣
      (𝓣).toAnn (radBig (p := p)) radSmall (tTildeExt p ε (radBig (p := p))) := by
  have := finiteIndex_ptStab hε hζ hrel hb hP hr
  have h0 := ptEval_tTilde_eq_zero_of_fixed hε hζ (ptStab (K := K) P.1) P.2 hr.1.le hr.2.le
    (fun σ hσ => hσ) (radBig (p := p)) hr.2 (tTildeExt p ε _) (ofRad_tTildeExt hε hζ _)
  rw [← (𝓣).annEval_toAnn P.2 (ptRadBig P hr)] at h0
  obtain ⟨y, hy⟩ := ((𝓣).annEval_eq_zero_iff P.2 (ptRadBig P hr) _).1 h0
  exact ⟨y, hy⟩
end GroundTheory.PAdicHodge.WAFrac
