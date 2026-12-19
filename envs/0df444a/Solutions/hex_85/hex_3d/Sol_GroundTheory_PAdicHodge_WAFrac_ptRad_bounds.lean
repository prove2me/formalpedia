-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.ptRad_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:19:03.149595+00:00
-- url     : https://prove2.me/submissions/a0f9608d-0c7e-4099-b126-3d565ad0c9d8

import Mathlib
import Definitions.hex_fe.hex_f4.Def_GroundTheory_PAdicHodge_WAFracFinal
import Definitions.hex_08.hex_0b.Def_GroundTheory_PAdicHodge_ExistsFactorAnn
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob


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
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {P : (𝓣).Pt}
    (h : ((inRad p (radRho (p := p)) : Set.Ioc (0 : ℝ) _) : ℝ) ≤ (𝓣).ptRad P.1 ∧
      (𝓣).ptRad P.1 ≤ (radRho (p := p) : ℝ)) :
    (p : ℝ)⁻¹ < (𝓣).ptRad P.1 ∧ (𝓣).ptRad P.1 < radTwo p :=
  ⟨(show (p : ℝ)⁻¹ < _ from (coe_radSmall (p := p)) ▸ radSmall_lt_inRad).trans_le h.1,
    h.2.trans_lt radRho_lt_radBig⟩
end GroundTheory.PAdicHodge.WAFrac
