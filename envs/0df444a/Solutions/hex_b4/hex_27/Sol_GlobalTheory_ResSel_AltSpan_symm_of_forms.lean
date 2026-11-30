-- Prove2me | solution 1 for GlobalTheory.ResSel.AltSpan.symm_of_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:01:23.00368+00:00
-- url     : https://prove2.me/submissions/3b2c3ad6-a4d1-4be6-8bc7-a4a0e86d74bb

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTwoOfGaloisHypothesis
import Theorems.hex_89.hex_62.Thm_GlobalTheory_ResSel_AltSpan_coboundary_of_vanish
import Theorems.hex_99.hex_82.Thm_GlobalTheory_ResSel_AltSpan_cocycle_conj
import Theorems.hex_70.hex_08.Thm_GlobalTheory_ResSel_AltSpan_symm_of_invariant
import Theorems.hex_dd.hex_95.Thm_GlobalTheory_ResSel_AltSpan_comb_vanish
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.AltSpan
variable {G K : Type} [Group G] [Field K] {r : ℕ} (T : G →* Matrix (Fin r) (Fin r) K)
namespace GlobalTheory.ResSel.AltSpan
theorem _root_.solution (hr : Odd r) (ε : G → K) (hspan : Submodule.span K (Set.range T) = ⊤) (σ : G →* G)
    (hσ : ∀ g, σ (σ g) = g) (hεσ : ∀ g, ε (σ g) = ε g) (A : Matrix (Fin r) (Fin r) K) (hA : IsUnit A)
    (hAT : ∀ g, (T (σ g))ᵀ * A * T g = ε g • A)
    (L : Subgroup G) (hN : L.Normal) (hLσ : ∀ h ∈ L, σ h ∈ L) (hL : ∀ h ∈ L, T h = 1) (z : G) (d : K)
    (hd : d ^ 2 - 1 ≠ 0) (hεz : ε z = 1) (hz : T z = d • (1 : Matrix (Fin r) (Fin r) K)) (hc : ∀ g, g * z * g⁻¹ * z⁻¹ ∈ L)
    {n : ℕ} (x : Fin n → G → Fin r → K) (hx : ∀ a g h, x a (g * h) = x a g + T g *ᵥ x a h)
    (hind : ∀ c : Fin n → K, (∃ m, ∀ g, ∑ a, c a • x a g = T g *ᵥ m - m) → c = 0) (c : Fin n → Fin n → K)
    (hq : ∀ h ∈ L, ∑ a, ∑ b, c a b * (x a h ⬝ᵥ (A *ᵥ x b (σ h)) - x a (σ h) ⬝ᵥ (A *ᵥ x b h)) = 0) (a b : Fin n) :
    c a b = c b a := by
  have hd1 : d ≠ 1 := by rintro rfl; simp at hd
  have hsym := symm_of_invariant T hr ε hspan σ hσ hεσ A hA hAT
  have hAs : ∀ p q : Fin r → K, p ⬝ᵥ (A *ᵥ q) = q ⬝ᵥ (A *ᵥ p) := fun p q => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have hzero : ∀ c : Fin n → K, (∀ h ∈ L, ∑ a, c a • x a h = 0) → c = 0 := fun c hc0 =>
    hind c (coboundary_of_vanish T L hL z d hd1 hz hc (fun g => ∑ a, c a • x a g) (fun g h => by
      simp only [hx, smul_add, Finset.sum_add_distrib, mulVec_sum, mulVec_smul]) hc0)
  have hσz : d • T (σ z) = 1 := by
    have := hAT z
    rw [hεz, one_smul, hz, Matrix.mul_smul, mul_one, ← Matrix.smul_mul, ← transpose_smul] at this
    have h3 : (d • T (σ z))ᵀ = 1 := hA.mul_right_cancel (by rw [this, one_mul])
    simpa using congrArg transpose h3
  let P : G → G → K := fun h h' => ∑ a, ∑ b, (c a b - c b a) * (x a h ⬝ᵥ (A *ᵥ x b (σ h')))
  have q1 : ∀ h ∈ L, P h h = 0 := fun h hh => by
    rw [← hq h hh]
    simp only [P, sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp only [hAs (x _ (σ h))]
  have q2 : ∀ h ∈ L, ∀ h' ∈ L, P h h' + P h' h = 0 := fun h hh h' hh' => by
    have e : P (h * h') (h * h') = P h h + P h' h' + (P h h' + P h' h) := by
      simp only [P, map_mul, hx, hL h hh, hL _ (hLσ h hh), one_mulVec, mulVec_add, add_dotProduct, dotProduct_add,
        mul_add, Finset.sum_add_distrib]
      ring
    rw [q1 _ (L.mul_mem hh hh'), q1 h hh, q1 h' hh'] at e
    simpa using e.symm
  have q3 : ∀ h ∈ L, ∀ h' ∈ L, P h h' = 0 := fun h hh h' hh' => by
    have e1 : P (z * h' * z⁻¹) h = d * P h' h := by
      simp only [P, cocycle_conj T _ (hx _) z h' (hL h' hh'), hz, smul_mulVec, one_mulVec, smul_dotProduct,
        Finset.mul_sum, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : d * P h (z * h' * z⁻¹) = P h h' := by
      simp only [P, map_mul, map_inv, cocycle_conj T _ (hx _) (σ z) (σ h') (hL _ (hLσ h' hh')), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      conv_rhs => rw [← one_mulVec (x b (σ h')), ← hσz, smul_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul]
      ring
    have e3 := q2 h hh _ (hN.conj_mem h' hh' z)
    have e4 := q2 h hh h' hh'
    rw [e1] at e3
    have : (d ^ 2 - 1) * P h h' = 0 := by linear_combination e2 - d * e3 + d ^ 2 * e4
    exact (mul_eq_zero.mp this).resolve_left hd
  have q4 : ∀ h' ∈ L, ∀ a, A *ᵥ (∑ b, (c a b - c b a) • x b (σ h')) = 0 := fun h' hh' a => by
    funext j
    refine congrFun (hzero (fun a => (A *ᵥ (∑ b, (c a b - c b a) • x b (σ h'))) j) fun h hh => ?_) a
    refine comb_vanish T hspan (fun a => x a h) (fun a => A *ᵥ (∑ b, (c a b - c b a) • x b (σ h'))) (fun g => ?_) j
    rw [← q3 _ (hN.conj_mem h hh g) h' hh']
    simp only [P, cocycle_conj T _ (hx _) g h (hL h hh), mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
  have q5 := hzero (fun b => c a b - c b a) fun h hh => by
    have := q4 _ (hLσ h hh) a
    rw [hσ] at this
    exact (mulVec_injective_iff_isUnit.mpr hA) (by rw [this, mulVec_zero])
  exact sub_eq_zero.mp (congrFun q5 b)
end GlobalTheory.ResSel.AltSpan
