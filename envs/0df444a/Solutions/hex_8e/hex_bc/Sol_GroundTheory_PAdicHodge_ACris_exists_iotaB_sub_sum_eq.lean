-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_iotaB_sub_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:43:05.539489+00:00
-- url     : https://prove2.me/submissions/0df4575f-c9d8-4392-8c74-e1e62dec15f8

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_67.hex_0e.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_1b.hex_58.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iota
import Theorems.hex_cb.hex_06.Thm_GroundTheory_PAdicHodge_coe_padicAlgCl_eq
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply
import Theorems.hex_03.hex_d2.Thm_GroundTheory_PAdicHodge_uBdR_mem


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
set_option maxHeartbeats 8000000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) {y : BCris hε} {k : PadicAlgCl p}
    (hk : iotaB hε hζ y = algebraMap 𝔹 𝔹dR (uBdR p + algClToBdR p k)) {n : ℕ} (f : Fin n → ℚ_[p])
    (g : Fin n → PadicAlgCl p) (hfg : ∑ i, f i • g i = k) (x : Fin n → 𝒪♭)
    (hx : ∀ i, PreTilt.untilt (x i) - 1 ∈ Ideal.span {(p : 𝒪)})
    (hθ : ∀ i, ((theta ℂ_[p] p (logTeich (hx i)) : 𝒪) : ℂ_[p]) = ((g i : PadicAlgCl p) : ℂ_[p])) :
    ∃ b : 𝔹, iotaB hε hζ (y - ∑ i, algebraMap ℚ_[p] (BCris hε) (f i) * logTeichB hε (hx i)) =
      algebraMap 𝔹 𝔹dR b ∧ thetaAlgHom p b = 0 := by
  refine ⟨uBdR p + algClToBdR p k -
    ∑ i, algebraMap ℚ_[p] 𝔹 (f i) * iota ℂ_[p] p (logTeich (hx i)), ?_, ?_⟩
  · have hterm : ∀ i, iotaB hε hζ (algebraMap ℚ_[p] (BCris hε) (f i) * logTeichB hε (hx i)) =
        algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 (f i) * iota ℂ_[p] p (logTeich (hx i))) := fun i => by
      rw [map_mul, iotaB_algebraMap_padic, IsScalarTower.algebraMap_apply ℚ_[p] 𝔹 𝔹dR, logTeichB,
        iotaB_algebraMap, iotaPlus_algebraMap, map_mul]
    rw [map_sub, map_sum, hk, Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, ← map_sub]
  · have h1 : thetaAlgHom p (uBdR p) = 0 := by
      rw [thetaAlgHom_apply, ← RingHom.mem_ker, ← IsPerfectoidField.maximalIdeal_bDeRhamPlus]
      exact uBdR_mem
    have h2 : ∀ i, thetaAlgHom p (algebraMap ℚ_[p] 𝔹 (f i) * iota ℂ_[p] p (logTeich (hx i))) =
        algebraMap ℚ_[p] ℂ_[p] (f i) * ((g i : PadicAlgCl p) : ℂ_[p]) := fun i => by
      rw [map_mul, AlgHom.commutes, thetaAlgHom_apply, thetaField_iota, hθ]
    have h3 : ((k : PadicAlgCl p) : ℂ_[p]) =
        ∑ i, algebraMap ℚ_[p] ℂ_[p] (f i) * ((g i : PadicAlgCl p) : ℂ_[p]) := by
      rw [← hfg, coe_padicAlgCl_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, coe_padicAlgCl_eq]
    rw [map_sub, map_add, h1, thetaAlgHom_algClToBdR, map_sum,
      Finset.sum_congr rfl fun i _ => h2 i, h3, zero_add, sub_self]
end GroundTheory.PAdicHodge.ACris
