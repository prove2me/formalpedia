-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annMap_awayToAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:08:11.683917+00:00
-- url     : https://prove2.me/submissions/3fbece58-4879-41f8-86eb-d5c1212188ab

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_69.hex_c7.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_annMap_coeAnn
import Theorems.hex_67.hex_c0.Thm_GroundTheory_PAdicHodge_WAEval_toB_galAway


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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (hσ : (p : ℝ)⁻¹ ≤ σ0)
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (z : 𝔸) :
    (galIso σ).annMap (awayToAnn ρ0 σ0 z) = awayToAnn ρ0 σ0 (ACris.galAway σ z) := by
  rw [awayToAnn, RingHom.comp_apply, TeichLift.TeichIso.annMap_coeAnn, RingHom.comp_apply]
  congr 1
  exact Subtype.ext (toB_galAway σ z).symm
end GroundTheory.PAdicHodge.WAFrac
