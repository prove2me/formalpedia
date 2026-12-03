-- Prove2me | solution 2 for GroundTheory.PAdicHodge.AInf.ker_fontaineTheta_comp_frobeniusEquiv_symm_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:14.685453+00:00
-- url     : https://prove2.me/submissions/2a2a9fbb-8ccc-480e-8146-683273b98193

import Mathlib
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
import Theorems.hex_b8.hex_cd.Thm_GroundTheory_PAdicHodge_ringEquiv_pow_apply_symm_pow_apply
import Theorems.hex_90.hex_94.Thm_GroundTheory_PAdicHodge_ringEquiv_symm_pow_apply_pow_apply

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
open WittVector
open GroundTheory.PAdicHodge.AInf
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
namespace GroundTheory.PAdicHodge.AInf
theorem _root_.solution {ξ : AInf K p}
    (hξ : RingHom.ker θ = Ideal.span {ξ}) (n : ℕ) :
    RingHom.ker ((fontaineTheta (normInteger K) p).comp ((φ).symm ^ n : AInf K p ≃+* AInf K p).toRingHom) =
      Ideal.span {(φ ^ n) ξ} := by
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hξ, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(φ ^ n) c, ?_⟩
    rw [← map_mul, ← hc, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ringEquiv_pow_apply_symm_pow_apply]
  · rintro ⟨c, rfl⟩
    refine ⟨((φ).symm ^ n) c, ?_⟩
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_mul,
      ringEquiv_symm_pow_apply_pow_apply]
end GroundTheory.PAdicHodge.AInf
