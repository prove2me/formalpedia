-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.norm_sub_one_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:03:39.200539+00:00
-- url     : https://prove2.me/submissions/dcb5bf5e-c0ff-477e-aaee-714456bc6880

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_d3.hex_17.Thm_GroundTheory_PAdicHodge_ACris_inv_p_lt_one
import Theorems.hex_68.hex_35.Thm_GroundTheory_PAdicHodge_AInf_norm_sub_one_pow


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
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) : ‖ε - 1‖ < 1 := by
  have h := AInf.norm_sub_one_pow (K := ℂ_[p]) hε hζ
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  by_contra hge
  push Not at hge
  have h1 : 1 ≤ ‖ε - 1‖ ^ (p - 1) := one_le_pow₀ hge
  have h2 : ‖(p : ℂ_[p])‖ ^ p < 1 :=
    pow_lt_one₀ (norm_nonneg _) (by rw [norm_natCast_p]; exact inv_p_lt_one) hp.out.ne_zero
  linarith
end GroundTheory.PAdicHodge.WAPeriodT
