-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.mem_unramifiedClosure_of_iotaPlus_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:51:02.313516+00:00
-- url     : https://prove2.me/submissions/188ad57d-c8c0-4287-adbe-150ca8b631dd

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Theorems.hex_d9.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iotaPlusAlg_apply
import Theorems.hex_c2.hex_b6.Thm_GroundTheory_PAdicHodge_ACris_phiPlusAlg_apply
import Theorems.hex_0b.hex_96.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_aCris_injective
import Theorems.hex_1c.hex_44.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_iterate_algebraMap
import Theorems.hex_22.hex_0b.Thm_GroundTheory_PAdicHodge_ACris_exists_root_of_aeval_eq_zero
import Theorems.hex_e9.hex_5c.Thm_GroundTheory_PAdicHodge_ACris_exists_theta_approx_of_phi_iterate
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_1b.hex_58.Thm_GroundTheory_PAdicHodge_ACris_thetaField_iota
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_68.hex_0f.Thm_GroundTheory_PAdicHodge_gal_mem_unramifiedClosure
import Theorems.hex_50.hex_7b.Thm_GroundTheory_PAdicHodge_mem_unramifiedClosure_of_forall_approx
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : BCrisPlus ℂ_[p] p} {β : PadicAlgCl p}
    (hx : iotaPlus ℂ_[p] p x = algClToBdR p β) : β ∈ unramifiedClosure p := by
  classical
  have hint : IsIntegral ℚ_[p] β := Algebra.IsIntegral.isIntegral β
  set Q := minpoly ℚ_[p] β
  have hQm : Q.Monic := minpoly.monic hint

  have hQ0 : aeval x Q = 0 := by
    apply iotaPlus_injective (K := ℂ_[p]) (p := p)
    rw [map_zero, ← iotaPlusAlg_apply, ← aeval_algHom_apply, iotaPlusAlg_apply, hx,
      aeval_algHom_apply, minpoly.aeval, map_zero]
  have hQn : ∀ n, aeval ((phiPlus ℂ_[p] p)^[n] x) Q = 0 := by
    intro n
    induction n with
    | zero => exact hQ0
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← phiPlusAlg_apply, aeval_algHom_apply, ih, map_zero]
  have hroot : ∀ n, ∃ r ∈ (Q.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots,
      iotaPlus ℂ_[p] p ((phiPlus ℂ_[p] p)^[n] x) = algClToBdR p r := fun n =>
    exists_root_of_aeval_eq_zero hQm (by
      rw [← iotaPlusAlg_apply, aeval_algHom_apply, hQn, map_zero])
  choose r hr hrx using hroot

  let f : ℕ → (Q.map (algebraMap ℚ_[p] (PadicAlgCl p))).roots.toFinset := fun n =>
    ⟨r n, Multiset.mem_toFinset.2 (hr n)⟩
  obtain ⟨a₁, a₂, hne, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hr12 : r a₁ = r a₂ := by
    have := congrArg Subtype.val hf
    simpa [f] using this
  obtain ⟨n₁, n₂, hlt, hr'⟩ : ∃ n₁ n₂, n₁ < n₂ ∧ r n₁ = r n₂ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a₁, a₂, h, hr12⟩
    · exact ⟨a₂, a₁, h, hr12.symm⟩
  set x' := (phiPlus ℂ_[p] p)^[n₁] x
  set N := n₂ - n₁
  have hN : 1 ≤ N := by omega
  have hfix : (phiPlus ℂ_[p] p)^[N] x' = x' := by
    apply iotaPlus_injective (K := ℂ_[p]) (p := p)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hrx, hrx, hr']

  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (p : ACris ℂ_[p] p)) x'
  obtain ⟨k, hk⟩ := s.2
  simp only at hs
  have hsk : algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (s : ACris ℂ_[p] p) =
      ((p : BCrisPlus ℂ_[p] p)) ^ k := by
    rw [← hk, map_pow, map_natCast]
  have hphik : ∀ n, (phiPlus ℂ_[p] p)^[n] (((p : BCrisPlus ℂ_[p] p)) ^ k) =
      ((p : BCrisPlus ℂ_[p] p)) ^ k := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_pow, map_natCast]
  have ha : (phi ℂ_[p] p)^[N] a = a := by
    apply algebraMap_aCris_injective
    rw [← phiPlus_iterate_algebraMap, ← hs, hsk, ← RingHom.coe_pow, map_mul, RingHom.coe_pow,
      hfix, hphik]
  obtain ⟨u₀, -⟩ := exists_theta_approx_of_phi_iterate hN ha 0

  have hθa : ((theta ℂ_[p] p a : 𝒪) : ℂ_[p]) = ((r n₁ * (p : PadicAlgCl p) ^ k : PadicAlgCl p) : ℂ_[p]) := by
    have h1 : iota ℂ_[p] p a = algClToBdR p (r n₁ * (p : PadicAlgCl p) ^ k) := by
      rw [← iotaPlus_algebraMap, ← hs, map_mul, hsk, map_pow, map_natCast, hrx, map_mul, map_pow,
        map_natCast]
    rw [← thetaField_iota, ← thetaAlgHom_apply, h1, thetaAlgHom_algClToBdR]
  have hpnorm : ‖(p : ℂ_[p])‖ = ‖(p : PadicAlgCl p)‖ := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends]
  have hmem : r n₁ * (p : PadicAlgCl p) ^ k ∈ unramifiedClosure p := by
    refine mem_unramifiedClosure_of_forall_approx fun m => ?_
    obtain ⟨u, hu, hu'⟩ := exists_theta_approx_of_phi_iterate hN ha m
    refine ⟨u, hu, ?_⟩
    rw [hθa, ← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends, hpnorm] at hu'
    exact hu'
  have hrU : r n₁ ∈ unramifiedClosure p := by
    have hpk : ((p : PadicAlgCl p) ^ k) ∈ unramifiedClosure p := pow_mem (natCast_mem _ p) k
    have hpk0 : ((p : PadicAlgCl p) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
    have := mul_mem hmem (inv_mem hpk)
    rwa [mul_assoc, mul_inv_cancel₀ hpk0, mul_one] at this

  have hQr : aeval (r n₁) Q = 0 := by
    have h := (mem_roots (hQm.map (algebraMap ℚ_[p] (PadicAlgCl p))).ne_zero).1 (hr n₁)
    rwa [IsRoot, eval_map, ← aeval_def] at h
  have hmin : minpoly ℚ_[p] (r n₁) = minpoly ℚ_[p] β :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hQr hQm).symm
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).1 hmin
  have hτ' : τ β = r n₁ := hτ
  have hβ : β = τ⁻¹ (r n₁) := by
    rw [← hτ', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rw [hβ]
  exact gal_mem_unramifiedClosure τ⁻¹ hrU
end GroundTheory.PAdicHodge.ACris
