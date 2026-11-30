-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.char_mem_hopfOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:29:44.150798+00:00
-- url     : https://prove2.me/submissions/8d16b69b-5394-428b-8f21-6209aa390157

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Theorems.hex_47.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_psi_pair
import Theorems.hex_d7.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_range_psi
import Theorems.hex_9e.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_isIntegral_pairWith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT.CharExt
namespace GlobalTheory.CompanionTheory.Ar.BT
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T]
    [IsIntegrallyClosed R] (A : Subalgebra R (T → R)), IsHopfOrder A →
    ∀ χ : T →* Rˣ, (fun t => ((χ t : Rˣ) : R)) ∈ A := by
  intro R _ _ T _ _ _ A hA χ
  classical
  cases nonempty_fintype T
  let K := FractionRing R
  have hinj := IsFractionRing.injective R K
  haveI : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 hinj
  obtain ⟨d, hd0, hd⟩ := hA.full
  haveI := hA.finite
  haveI := hA.projective
  obtain ⟨n, p, g, hp, hg, hpg⟩ := Module.Finite.exists_comp_eq_id_of_projective R A
  set c : T → R := fun t => ((χ t : Rˣ) : R) with hcdef
  let cK : T → K := fun t => algebraMap R K (c t)
  have hmul : ∀ x y, cK (x * y) = cK x * cK y := by
    intro x y; simp [cK, c]
  have h1 : cK 1 = 1 := by simp [cK, c]
  let x : A := ⟨d • c, hd c⟩
  have hr : ∀ i : Fin n, ∃ r : R, g x i = d * r := by
    intro i
    let li : Module.Dual R A := (LinearMap.proj i).comp g
    have hl : psi (K := K) d hd li ∈ dualOrder K A := by
      rw [← range_psi hd0 hd]; exact ⟨li, rfl⟩
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_pairWith hA hmul h1 hl)
    refine ⟨r, hinj ?_⟩
    have := psi_pair (K := K) hd0 hd li (d • c) (hd c)
    change _ = algebraMap R K (li x) at this
    change algebraMap R K (li x) = _
    rw [← this, map_mul, hr]
    simp only [pairWith, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, cK]
    ring
  choose r hr using hr
  have hx : p (g x) = x := by
    have := LinearMap.congr_fun hpg x
    simpa using this
  rw [LinearMap.pi_apply_eq_sum_univ p (g x)] at hx
  simp only [hr, mul_smul, ← Finset.smul_sum] at hx
  have hc : c = ((∑ i, r i • p (fun j => if i = j then 1 else 0) : A) : T → R) := by
    funext t
    have e := congrArg (fun a : A => (a : T → R) t) hx
    apply mul_left_cancel₀ hd0
    exact e.symm
  rw [hc]
  exact Subtype.property _
end GlobalTheory.CompanionTheory.Ar.BT
