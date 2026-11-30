-- Prove2me | solution 1 for GroundTheory.PAdicHodge.bDeRham_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:12:24.743128+00:00
-- url     : https://prove2.me/submissions/4ec9fa7c-c607-450d-b712-9a6f9d010a87

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_57.hex_e5.Thm_GroundTheory_PAdicHodge_bDeRham_exists_level
import Theorems.hex_48.hex_60.Thm_GroundTheory_PAdicHodge_grMap_zero_algebraMap
import Theorems.hex_63.hex_9a.Thm_GroundTheory_PAdicHodge_grMap_mem_invariants
import Theorems.hex_8f.hex_bb.Thm_GroundTheory_PAdicHodge_level_eq_zero_of_invariant
import Theorems.hex_6b.hex_f8.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_mem_fil_zero_iff
import Theorems.hex_a4.hex_1d.Thm_GroundTheory_PAdicHodge_algebraMap_intermediateField_cp
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR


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
open IsLocalRing TensorProduct Module
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (x : 𝔹dR) (hx : ∀ σ : Gal(PadicAlgCl p/K), σ • x = x) :
    ∃ k : K, algebraMap K 𝔹dR k = x := by
  by_cases h0 : x = 0
  · exact ⟨0, by rw [map_zero, h0]⟩
  obtain ⟨i, hi, hi'⟩ := bDeRham_exists_level h0
  obtain rfl := level_eq_zero_of_invariant K hx hi hi'
  have hinv := grMap_mem_invariants K ⟨x, hi⟩ hx
  rw [cpTwistRep_invariants_zero K] at hinv
  obtain ⟨k, hk⟩ := hinv
  refine ⟨k, ?_⟩
  rw [algebraMap_intermediateField_bDeRham]
  by_contra hne
  have hy0 : x - algebraMap 𝔹 𝔹dR (algClToBdR p k) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hyinv : ∀ σ : Gal(PadicAlgCl p/K), σ • (x - algebraMap 𝔹 𝔹dR (algClToBdR p k)) =
      x - algebraMap 𝔹 𝔹dR (algClToBdR p k) := fun σ => by
    rw [smul_sub, hx σ, ← algebraMap_intermediateField_bDeRham,
      gal_smul_algebraMap_intermediateField_bDeRham]
  have hk0 : algebraMap 𝔹 𝔹dR (algClToBdR p k) ∈ Fil 0 :=
    (IsPerfectoidField.mem_fil_zero_iff ℂ_[p] p).2 ⟨_, rfl⟩
  have hgr0 := grMap_zero_algebraMap (algClToBdR p k) hk0
  rw [thetaAlgHom_algClToBdR] at hgr0
  have hy : x - algebraMap 𝔹 𝔹dR (algClToBdR p k) ∈ Fil 0 := Submodule.sub_mem _ hi hk0
  have hgr : IsPerfectoidField.grMap maximalIdeal_eq_span_tBdR 0
      (⟨x - algebraMap 𝔹 𝔹dR (algClToBdR p k), hy⟩ : Fil 0) = 0 := by
    have e : (⟨x - algebraMap 𝔹 𝔹dR (algClToBdR p k), hy⟩ : Fil 0) =
        ⟨x, hi⟩ - ⟨algebraMap 𝔹 𝔹dR (algClToBdR p k), hk0⟩ := rfl
    rw [e, map_sub, hgr0, ← hk, Algebra.linearMap_apply, algebraMap_intermediateField_cp, sub_self]
  have hy1 : x - algebraMap 𝔹 𝔹dR (algClToBdR p k) ∈ Fil (0 + 1) :=
    (IsPerfectoidField.grMap_eq_zero_iff maximalIdeal_eq_span_tBdR _).1 hgr
  obtain ⟨j, hj, hj'⟩ := bDeRham_exists_level hy0
  obtain rfl := level_eq_zero_of_invariant K hyinv hj hj'
  exact hj' hy1
end GroundTheory.PAdicHodge
