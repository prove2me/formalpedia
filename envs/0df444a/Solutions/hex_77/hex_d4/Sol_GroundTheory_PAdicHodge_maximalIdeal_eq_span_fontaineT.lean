-- Prove2me | solution 1 for GroundTheory.PAdicHodge.maximalIdeal_eq_span_fontaineT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:59:37.073804+00:00
-- url     : https://prove2.me/submissions/9637463b-f24f-439c-a79b-487a4e95e90f

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_67.hex_80.Def_GroundTheory_PAdicHodge_BdRLattice
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Theorems.hex_d5.hex_4f.Thm_GroundTheory_PAdicHodge_isUnit_of_sub_one_mem
import Theorems.hex_f0.hex_3b.Thm_GroundTheory_PAdicHodge_AInf_fontaineTheta_frobeniusEquiv_symm_pow_mu
import Theorems.hex_92.hex_2c.Thm_GroundTheory_PAdicHodge_AInf_ker_fontaineTheta_eq_span_xi
import Theorems.hex_bb.hex_68.Thm_GroundTheory_PAdicHodge_AInf_mu_eq_xi_mul
import Theorems.hex_56.hex_44.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_maximalIdeal_bDeRhamPlus_eq_span
import Theorems.hex_28.hex_1b.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_thetaBDeRhamPlusField_wittToBDeRhamPlus
import Theorems.hex_d7.hex_23.Thm_GroundTheory_PAdicHodge_logOnePlus_eq_mul
import Theorems.hex_22.hex_41.Thm_GroundTheory_PAdicHodge_maximalIdeal_bDeRhamPlus_eq_span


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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt (φi ε) ≠ 1) : 𝔪 = span {fontaineT ε hε} := by
  have hξ := AInf.ker_fontaineTheta_eq_span_xi hε hζ
  have h1 := IsPerfectoidField.maximalIdeal_bDeRhamPlus_eq_span hξ
  have hv : IsUnit (wittToBDeRhamPlus 𝒪 p ((WittVector.frobeniusEquiv p 𝒪♭).symm (AInf.mu ε))) := by
    by_contra h
    have h2 := (IsLocalRing.mem_maximalIdeal _).2 h
    rw [IsPerfectoidField.maximalIdeal_bDeRhamPlus, RingHom.mem_ker,
      IsPerfectoidField.thetaBDeRhamPlusField_wittToBDeRhamPlus] at h2
    have h3 := AInf.fontaineTheta_frobeniusEquiv_symm_pow_mu ε 1
    rw [pow_one, pow_one] at h3
    rw [h3] at h2
    exact hζ (sub_eq_zero.1 (Subtype.ext h2))
  obtain ⟨u, hu1, ht⟩ := logOnePlus_eq_mul (muBdR_mem hε)
  have hu := isUnit_of_sub_one_mem hu1
  have hμ : muBdR p ε = wittToBDeRhamPlus 𝒪 p (AInf.xi ε) *
      wittToBDeRhamPlus 𝒪 p ((WittVector.frobeniusEquiv p 𝒪♭).symm (AInf.mu ε)) := by
    rw [muBdR, ← map_mul, ← AInf.mu_eq_xi_mul]
  rw [fontaineT, ht, hμ, mul_assoc, Ideal.span_singleton_mul_right_unit (hv.mul hu), h1]
end GroundTheory.PAdicHodge
