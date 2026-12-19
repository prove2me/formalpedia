-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.ptEval_tTilde_eq_zero_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:36:38.573686+00:00
-- url     : https://prove2.me/submissions/0efdeefc-c7a1-4799-a4a8-1e4ea17850c1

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
import Theorems.hex_d5.hex_c8.Thm_GroundTheory_PAdicHodge_WAFrac_exists_bCrisPlus_ann
import Theorems.hex_c7.hex_b7.Thm_GroundTheory_PAdicHodge_WAFrac_galPlus_eq_of_tildeMap
import Theorems.hex_95.hex_61.Thm_GroundTheory_PAdicHodge_WAFrac_exists_mul_eq_periodTPlus_pow
import Theorems.hex_5b.hex_5a.Thm_GroundTheory_PAdicHodge_WAFrac_ptEval_tTilde_eq_zero_of_dvd
import Theorems.hex_03.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iota_injective
import Theorems.hex_1a.hex_21.Thm_GroundTheory_PAdicHodge_WAEval_iota_injective
import Theorems.hex_22.hex_ff.Thm_GroundTheory_PAdicHodge_WAFrac_exists_eigen_vanishing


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
include hε hζ
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution [FiniteDimensional ℚ_[p] K] (H : Subgroup Gal(PadicAlgCl p/K))
    [H.FiniteIndex] {ξ' : (𝓣).int} (hξ' : (𝓣).IsPrimOne ξ') (hr0 : (p : ℝ)⁻¹ ≤ (𝓣).ptRad ξ')
    (hr1 : (𝓣).ptRad ξ' ≤ radTwo p)
    (hfix : ∀ σ ∈ H, ∃ u : (𝓣).int, IsUnit u ∧ ((galIso σ).ψ ξ' : WC p) = u * ξ')
    (ρ : Set.Ioo (0 : ℝ) 1) (hρ : (𝓣).ptRad ξ' < ρ) (w : (𝓣).RobbaExt ρ)
    (hw : (𝓣).ofRad ρ w = tTilde p ε) :
    (𝓣).ptEval hξ' hρ.le w = 0 := by
  obtain ⟨k, z, hz0, hφz, hHz, hzall, hzvan⟩ := exists_eigen_vanishing hε hζ H hξ' hfix
  obtain ⟨-, b, -, hι, hann⟩ := exists_bCrisPlus_ann k z hφz
  have hb0 : b ≠ 0 := by
    rintro rfl
    obtain ⟨w₀, hw₀⟩ := hzall (rhoMid p)
    have h := hι (rhoMid p) inv_p_lt_rhoMid w₀ hw₀
    rw [map_zero] at h
    have : w₀ = 0 := iota_injective inv_p_lt_rhoMid (by rw [← h, map_zero])
    rw [this, map_zero] at hw₀
    exact hz0 hw₀.symm
  have hbH : ∀ σ ∈ H, ∃ q : ℚ_[p], σ • b = algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q * b := fun σ hσ =>
    (hHz σ hσ).imp fun q hq => galPlus_eq_of_tildeMap hι (hzall (rhoMid p)) σ hq.2
  obtain ⟨δ, M, hδ⟩ := exists_mul_eq_periodTPlus_pow hε hζ H hb0 hbH
  obtain ⟨zρ, hzρ⟩ := hzall ρ
  exact ptEval_tTilde_eq_zero_of_dvd hε hζ hξ' hr0 hr1 hδ ρ hρ
    (fun ρ0 σ0 hσ h0 hρ' => hann ρ0 σ0 hσ h0 ρ hρ' zρ hzρ) (hzvan ρ hρ zρ hzρ) w hw
end GroundTheory.PAdicHodge.WAFrac
