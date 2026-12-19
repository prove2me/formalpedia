-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.tendsto_logTail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:15:26.929138+00:00
-- url     : https://prove2.me/submissions/51bd7467-4d50-4249-b7ea-e8e46abddd92

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_b3.hex_91.Thm_GroundTheory_PAdicHodge_WAPeriodT_cauchySeq_logPSum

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
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge.WAPeriodT
theorem _root_.solution {ρ : Set.Ioo (0 : ℝ) 1} {z : 𝔸} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ σ : Set.Ioc (0 : ℝ) ρ, (𝓣).extNorm ρ σ (awayToExt p ρ z) ≤ a) (k : ℕ) :
    Tendsto (fun N => awayToExt p ρ (logPSum p z k N)) atTop (𝓝 (logTail p ρ z k)) :=
  (cauchySeq_logPSum ha0 ha1 hz k).tendsto_limUnder
end GroundTheory.PAdicHodge.WAPeriodT
