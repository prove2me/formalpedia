-- Prove2me | solution 1 for GlobalTheory.ResSel.SpanOddPf.span_abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:10:46.868174+00:00
-- url     : https://prove2.me/submissions/baee0061-044b-4a96-8f80-efbd397f9090

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_cc.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_SkolemNoether
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
import Theorems.hex_b4.hex_7e.Thm_GlobalTheory_ResSel_SpanOddPf_coeff_eq_zero
import Theorems.hex_31.hex_0d.Thm_GlobalTheory_ResSel_SpanOddPf_coc_conj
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
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SpanOddPf
open Matrix
variable {G K : Type} [Group G] [Field K] {r : ℕ}
namespace GlobalTheory.ResSel.SpanOddPf
theorem _root_.solution (ρ₁ ρ₂ : G →* Matrix (Fin r) (Fin r) K) (σ : G →* G) (L : Subgroup G) [hn : L.Normal] (z : G) (d e : K)
    (hσ : ∀ h ∈ L, σ h ∈ L) (hL₁ : ∀ h ∈ L, ρ₁ h = 1) (hL₂ : ∀ h ∈ L, ρ₂ h = 1)
    (hde : d ≠ e) (z₁ : ρ₁ z = d • (1 : Matrix (Fin r) (Fin r) K)) (z₂ : ρ₂ z = e • (1 : Matrix (Fin r) (Fin r) K))
    (z₃ : ρ₂ (σ z) = d • (1 : Matrix (Fin r) (Fin r) K)) (z₄ : ρ₁ (σ z) = e • (1 : Matrix (Fin r) (Fin r) K))
    (h₁ : Submodule.span K (Set.range ρ₁) = ⊤) (h₂ : Submodule.span K (Set.range (ρ₂.comp σ)) = ⊤)
    (hd : ¬ ∃ A : Matrix (Fin r) (Fin r) K, IsUnit A ∧ ∀ g, ρ₂ (σ g) * A = A * ρ₁ g) {n n' : ℕ} (x : Fin n → G → Fin r → K) (y : Fin n' → G → Fin r → K)
    (hx : ∀ a g h, x a (g * h) = x a g + ρ₁ g *ᵥ x a h) (hy : ∀ a g h, y a (g * h) = y a g + ρ₂ g *ᵥ y a h)
    (ix : ∀ u : Fin n → K, (∀ h ∈ L, ∑ a, u a • x a h = 0) → u = 0)
    (iy : ∀ u : Fin n' → K, (∀ h ∈ L, ∑ a, u a • y a h = 0) → u = 0) (c : Fin n → Fin n' → K)
    (hc : ∀ h ∈ L, ∑ a, ∑ b, c a b * (x a h ⬝ᵥ y b h - x a (σ h) ⬝ᵥ y b (σ h)) = 0) : c = 0 := by
  let B : (Fin n → Fin r → K) → (Fin n' → Fin r → K) → K := fun u v => ∑ a, ∑ b, c a b * (u a ⬝ᵥ v b)
  have hc' : ∀ h ∈ L, B (x · h) (y · h) - B (x · (σ h)) (y · (σ h)) = 0 := by
    intro h hh
    rw [← hc h hh]
    simp only [B, mul_sub, Finset.sum_sub_distrib]
  have Badd : ∀ u u' v v', B (fun a => u a + u' a) (fun b => v b + v' b) = B u v + B u v' + B u' v + B u' v' := by
    intro u u' v v'
    simp only [B, add_dotProduct, dotProduct_add, mul_add, Finset.sum_add_distrib]
    ring
  have Bl : ∀ (t : K) u v, B (fun a => t • u a) v = t * B u v := by
    intro t u v
    simp only [B, smul_dotProduct, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have Br : ∀ (t : K) u v, B u (fun a => t • v a) = t * B u v := by
    intro t u v
    simp only [B, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have pol : ∀ h ∈ L, ∀ k ∈ L, B (x · h) (y · k) + B (x · k) (y · h) - B (x · (σ h)) (y · (σ k))
      - B (x · (σ k)) (y · (σ h)) = 0 := by
    intro h hh k hk
    have h3 := hc' _ (L.mul_mem hh hk)
    simp only [map_mul, hx, hy, hL₁ h hh, hL₂ h hh, hL₁ _ (hσ h hh), hL₂ _ (hσ h hh), one_mulVec] at h3
    rw [Badd, Badd] at h3
    linear_combination h3 - hc' h hh - hc' k hk
  have pol' : ∀ h ∈ L, ∀ k ∈ L, ∀ g, B (x · h) (fun b => ρ₂ g *ᵥ y b k) + B (fun a => ρ₁ g *ᵥ x a k) (y · h)
      - B (x · (σ h)) (fun b => ρ₂ (σ g) *ᵥ y b (σ k)) - B (fun a => ρ₁ (σ g) *ᵥ x a (σ k)) (y · (σ h)) = 0 := by
    intro h hh k hk g
    have h3 := pol h hh _ (hn.conj_mem k hk g)
    simp only [map_mul, map_inv, coc_conj ρ₁ _ (hx _) _ _ (hL₁ k hk), coc_conj ρ₂ _ (hy _) _ _ (hL₂ k hk),
      coc_conj ρ₁ _ (hx _) _ _ (hL₁ _ (hσ k hk)), coc_conj ρ₂ _ (hy _) _ _ (hL₂ _ (hσ k hk))] at h3
    exact h3
  have sep : ∀ h ∈ L, ∀ k ∈ L, ∀ g, B (fun a => ρ₁ g *ᵥ x a k) (y · h) =
      B (x · (σ h)) (fun b => ρ₂ (σ g) *ᵥ y b (σ k)) := by
    intro h hh k hk g
    have h3 := pol' h hh k hk (g * z)
    simp only [map_mul, z₁, z₂, z₃, z₄, Matrix.mul_smul, mul_one, smul_mulVec] at h3
    rw [Bl, Bl, Br, Br] at h3
    apply mul_left_cancel₀ (sub_ne_zero.2 hde)
    linear_combination h3 - e * pol' h hh k hk g
  have key : ∀ h ∈ L, ∀ k ∈ L, ∀ Y : Matrix (Fin r) (Fin r) K, B (fun a => Y *ᵥ x a k) (y · h) = 0 := by
    intro h hh k hk Y
    let f₁ : Matrix (Fin r) (Fin r) K →ₗ[K] K :=
      { toFun := fun Y => B (fun a => Y *ᵥ x a k) (y · h)
        map_add' := fun Y Y' => by
          simp only [B, add_mulVec, add_dotProduct, mul_add, Finset.sum_add_distrib]
        map_smul' := fun t Y => by simp only [smul_mulVec, Bl, RingHom.id_apply, smul_eq_mul] }
    let f₂ : Matrix (Fin r) (Fin r) K →ₗ[K] K :=
      { toFun := fun Y => B (x · (σ h)) (fun b => Y *ᵥ y b (σ k))
        map_add' := fun Y Y' => by
          simp only [B, add_mulVec, dotProduct_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun t Y => by simp only [smul_mulVec, Br, RingHom.id_apply, smul_eq_mul] }
    have := coeff_eq_zero ρ₁ (ρ₂.comp σ) h₁ h₂ hd f₁ f₂ (sep h hh k hk)
    exact LinearMap.congr_fun this Y
  have step : ∀ k ∈ L, ∀ q, (fun b => ∑ a, c a b * x a k q) = 0 := by
    intro k hk q
    apply iy
    intro h hh
    funext p
    have := key h hh k hk (Matrix.single p q 1)
    simp only [B, single_mulVec, one_mul] at this
    rw [Finset.sum_comm] at this
    rw [Pi.zero_apply, ← this, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (Function.update (0 : Fin r → K) p (x a k q)) = Pi.single p (x a k q) from rfl, single_dotProduct, mul_assoc]
  funext a b
  have := ix (fun a => c a b) (fun k hk => by
    funext q
    simpa [Finset.sum_apply] using congrFun (step k hk q) b)
  exact congrFun this a
end GlobalTheory.ResSel.SpanOddPf
