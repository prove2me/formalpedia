-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_eq_mul_periodTCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:03:08.531372+00:00
-- url     : https://prove2.me/submissions/331c5883-aa8b-4c12-8956-d73108cf4700

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_bc.hex_10.Thm_GroundTheory_PAdicHodge_ACris_iotaB_mem_range_iff
import Theorems.hex_aa.hex_e1.Thm_GroundTheory_PAdicHodge_ACris_iotaB_periodTCris
import Theorems.hex_e3.hex_e2.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris
import Theorems.hex_5e.hex_c7.Thm_GroundTheory_PAdicHodge_Moves_mul
import Theorems.hex_bf.hex_7c.Thm_GroundTheory_PAdicHodge_fontaineT_ne_zero
import Theorems.hex_77.hex_d4.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_fontaineT
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Theorems.hex_f9.hex_04.Thm_GroundTheory_PAdicHodge_ACris_phi_periodT_eq_mul
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867

/- Private copy of GroundTheory.PAdicHodge.ACris.isUnit_periodTCris with its own proof. -/
section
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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.isUnit_periodTCris : IsUnit (periodTCris hε) :=
  IsLocalization.Away.algebraMap_isUnit _
end GroundTheory.PAdicHodge.ACris
end
end

/- Private copy of GroundTheory.PAdicHodge.ACris.phiB_algebraMap with its own proof. -/
section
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
set_option maxHeartbeats 4000000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField K p]
variable {K p}
variable {ε : PreTilt (normInteger K) p}
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.phiB_algebraMap (hε : PreTilt.untilt ε = 1) (x : BCrisPlus K p) :
    phiB hε (algebraMap (BCrisPlus K p) (BCris hε) x) =
      algebraMap (BCrisPlus K p) (BCris hε) (phiPlus K p x) :=
  IsLocalization.lift_eq _ x
end GroundTheory.PAdicHodge.ACris
end
end

/- Private copy of GroundTheory.PAdicHodge.ACris.phiB_periodTCris with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.phiB_periodTCris : phiB hε (periodTCris hε) = (p : BCris hε) * periodTCris hε :=
  ((phiB_algebraMap hε _).trans
    (congrArg _ ((phiPlus_algebraMap _).trans (congrArg _ (phi_periodT_eq_mul hε))))).trans
    (by simp only [map_mul, map_natCast])
end GroundTheory.PAdicHodge.ACris
end
end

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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 4000000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) {y : BCris hε}
    (hφ : phiB hε y = (p : BCris hε) * y) {b : 𝔹} (hιy : iotaB hε hζ y = algebraMap 𝔹 𝔹dR b)
    (hθb : thetaAlgHom p b = 0) :
    ∃ l : ℚ_[p], y = algebraMap ℚ_[p] (BCris hε) l * periodTCris hε := by
  have : IsDomain (BCris hε) := isDomain_bCris hε hζ
  have hιt : iotaB hε hζ (periodTCris hε) = algebraMap 𝔹 𝔹dR (fontaineT ε hε) :=
    (iotaB_periodTCris hε hζ).trans (congrArg _ (iota_periodT hε))
  have hbm : b ∈ maximalIdeal 𝔹 := by
    rw [IsPerfectoidField.maximalIdeal_bDeRhamPlus, RingHom.mem_ker, ← thetaAlgHom_apply]
    exact hθb
  rw [maximalIdeal_eq_span_fontaineT hε hζ, Ideal.mem_span_singleton'] at hbm
  obtain ⟨a, ha⟩ := hbm
  have htu := isUnit_periodTCris hε
  obtain ⟨z, hz⟩ : ∃ z, z = y * ↑htu.unit⁻¹ := ⟨_, rfl⟩
  have hzt : z * periodTCris hε = y := by rw [hz, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hpu : IsUnit ((p : BCris hε) * periodTCris hε) := by
    refine IsUnit.mul ?_ htu
    have e : (p : BCris hε) = algebraMap ℚ_[p] (BCris hε) (p : ℚ_[p]) := by rw [map_natCast]
    rw [e]
    exact (isUnit_iff_ne_zero.2 (by exact_mod_cast hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)).map _
  have hφz : phiB hε z = z := by
    apply hpu.mul_right_cancel
    have e : phiB hε z * phiB hε (periodTCris hε) = phiB hε y := by rw [← map_mul, hzt]
    have hφt : phiB hε (periodTCris hε) = (p : BCris hε) * periodTCris hε := phiB_periodTCris hε
    linear_combination e + hφ - phiB hε z * hφt - (p : BCris hε) * hzt
  have hιz : iotaB hε hζ z = algebraMap 𝔹 𝔹dR a := by
    have hιt0 : iotaB hε hζ (periodTCris hε) ≠ 0 := by
      rw [hιt]
      exact fun h => fontaineT_ne_zero hε hζ
        (IsFractionRing.injective 𝔹 𝔹dR (h.trans (map_zero _).symm))
    apply mul_right_cancel₀ hιt0
    have e1 : iotaB hε hζ z * iotaB hε hζ (periodTCris hε) = iotaB hε hζ y := by rw [← map_mul, hzt]
    have e2 : algebraMap 𝔹 𝔹dR b = algebraMap 𝔹 𝔹dR a * algebraMap 𝔹 𝔹dR (fontaineT ε hε) := by
      rw [← ha, map_mul]
    linear_combination e1 + hιy + e2 - algebraMap 𝔹 𝔹dR a * hιt
  obtain ⟨l, hl⟩ := (iotaB_mem_range_iff hε hζ hφz).1 ⟨a, hιz.symm⟩
  exact ⟨l, by rw [← hzt, hl]⟩
end GroundTheory.PAdicHodge.ACris
