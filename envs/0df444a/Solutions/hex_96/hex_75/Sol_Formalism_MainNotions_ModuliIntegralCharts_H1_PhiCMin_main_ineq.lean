-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin.main_ineq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:07:43.930138+00:00
-- url     : https://prove2.me/submissions/d35392ae-e41d-44e8-a2fa-1108c3c7e885

import Definitions.hex_98.hex_d5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinR
import Definitions.hex_47.hex_b9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinI
import Definitions.hex_59.hex_51.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinC
import Definitions.hex_29.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinE
import Definitions.hex_91.hex_dc.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinF
import Definitions.hex_d4.hex_75.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCTie
import Definitions.hex_1d.hex_9e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PhiCMinK
import Theorems.hex_ab.hex_bb.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_muC_sq
import Theorems.hex_cf.hex_ff.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_muC_pos
import Theorems.hex_ef.hex_2f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_repr_left
import Theorems.hex_26.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_repr_right
import Theorems.hex_c5.hex_e4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_Kmat_det
import Theorems.hex_10.hex_40.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_bs_comp
import Theorems.hex_4b.hex_f9.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_Pm_comm
import Theorems.hex_f8.hex_42.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_Pm_skew
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_76.hex_d5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_Pm_ne_zero
import Theorems.hex_c2.hex_55.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_Pm_psd
import Theorems.hex_ff.hex_e4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_bs_apply
import Theorems.hex_7f.hex_5d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_exists_theta
import Theorems.hex_ec.hex_7b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_gram_expand
import Theorems.hex_b1.hex_a7.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_halfTrace_holds
import Theorems.hex_0e.hex_ca.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_l_expand
import Theorems.hex_00.hex_cd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_lower_bound
import Theorems.hex_d2.hex_aa.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_shortDual_holds
import Theorems.hex_57.hex_53.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PhiCMin_whiten_holds
import Theorems.hex_df.hex_39.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_phiCTie_holds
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
open NumberField Module Formalism.MainNotions.ModuliIntegralCharts Matrix
variable {E : Type} [Field E] [NumberField E] {Y : Type} [AddCommGroup Y] [Module (𝓞 E) Y] {d : ℕ}
variable {cj : E → E} (hcj : ∀ (φ : E →+* ℂ) (z : E), φ (cj z) = star (φ z))
include hcj
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
theorem _root_.solution (hne : ∃ z : E, cj z ≠ z) [Module.Free ℤ Y] [Module.Finite ℤ Y] (hd : 0 < d)
    (b : Basis (Fin d) ℤ Y) (β : SymB cj Y)
    (hG : (Matrix.of fun a c => (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (b a) (b c)).PosDef)
    (l : SymB cj Y →ₗ[ℝ] ℝ)
    (hint : ∀ β' : SymB cj Y, (∀ a c, ∃ z : ℤ, (β' : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a c = z) →
      ∃ z : ℤ, l β' = z)
    (hpos : ∀ β' : SymB cj Y, (∀ a, 0 ≤ (β' : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) a a) → β' ≠ 0 → 0 < l β')
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : Fin d → Fin d → ℤ, LinearIndependent ℤ c ∧ ∀ j,
      (fun i => (c j i : ℝ)) ⬝ᵥ ((Matrix.of fun a c => (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (b a) (b c)) *ᵥ
        fun i => (c j i : ℝ)) ≤ (1 / 2) * l β * ((d : ℝ) / muC E + δ) ^ 2 := by
  classical
  obtain ⟨m, x, x', htie⟩ := phiCTie_holds E cj Y l hint
  obtain ⟨θ, hθ0, hθ⟩ := exists_theta hcj hne
  have hθs : ∀ σ : E →+* ℂ, star (σ (θ : E)) = -σ (θ : E) := fun σ => by rw [← hcj, hθ, map_neg]
  set G := Matrix.of fun a c => (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (b a) (b c) with hGdef
  set L : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a c => l (Pm hcj (bs b a) (bs b c)) / 2 with hLdef
  set K := Kmat b θ with hKdef
  have hPmsum : ∀ t : Fin d → ℝ, Pm hcj (∑ a, t a • bs b a) (∑ a, t a • bs b a) =
      ∑ a, ∑ c, (t a * t c) • Pm hcj (bs b a) (bs b c) := by
    intro t
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm (f := fun x y => (t x * t y) • Pm hcj (bs b y) (bs b x))]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]
  have hLq : ∀ t : Fin d → ℝ, t ⬝ᵥ (L *ᵥ t) =
      l (Pm hcj (∑ a, t a • bs b a) (∑ a, t a • bs b a)) / 2 := by
    intro t
    rw [hPmsum]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec, hLdef, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  have hbs_ne : ∀ t : Fin d → ℝ, t ≠ 0 → ∑ a, t a • bs b a ≠ 0 := by
    intro t ht h0
    apply ht
    funext a
    have h1 := LinearMap.congr_fun h0 (b a)
    simpa [bs_apply, Basis.repr_self, Finsupp.single_apply, LinearMap.sum_apply] using h1
  have hLsym : ∀ a c, L a c = L c a := by
    intro a c
    simp only [hLdef, Matrix.of_apply, Pm_comm hcj (bs b a) (bs b c)]
  have hLpd : L.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun t ht => ?_
    · exact Matrix.IsHermitian.ext fun i j => by rw [star_trivial, hLsym]
    · rw [star_trivial, hLq]
      have := hpos _ (Pm_psd hcj _) (Pm_ne_zero hcj (hbs_ne t ht))
      linarith
  obtain ⟨R, hRdet, hLR⟩ := whiten_holds d L hLpd
  have hKG : Kᵀ * G = -(G * K) := by
    ext a c
    simp only [hKdef, hGdef, Kmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.neg_apply]
    rw [repr_left b (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (θ • b a) (b c),
      repr_right b (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (θ • b c) (b a)]
    have hbal := β.2.2 θ (-θ) (by rw [hθ]; exact map_neg (algebraMap (𝓞 E) E) θ) (b a) (b c)
    rw [hbal, neg_smul, map_neg]
  have hKL : K * L = -(L * Kᵀ) := by
    ext a c
    have e1 : (K * L) a c = l (Pm hcj (bs b a ∘ₗ smulZ θ) (bs b c)) / 2 := by
      rw [bs_comp b θ a]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Matrix.mul_apply, hLdef, hKdef, Matrix.of_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : (L * Kᵀ) a c = l (Pm hcj (bs b a) (bs b c ∘ₗ smulZ θ)) / 2 := by
      rw [bs_comp b θ c]
      simp only [map_sum, map_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, hLdef,
        hKdef, Matrix.of_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Matrix.neg_apply, e1, e2, Pm_skew hcj θ hθs, map_neg]
    ring
  have hKdet : IsUnit K.det := Kmat_det b θ (fun h => hθ0 (by rw [h]; simp))
  have htr : trace (L * G) = l β := by
    rw [l_expand hcj b l β]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hLdef, hGdef, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [β.2.1 (b c) (b a)]
    ring
  have hlow : ∀ t : Fin d → ℤ, t ≠ 0 →
      muC E ^ 2 ≤ (fun i => (t i : ℝ)) ⬝ᵥ (L *ᵥ fun i => (t i : ℝ)) := by
    intro t ht
    rw [hLq, muC_sq]
    have hη : ∑ a, (t a : ℝ) • bs b a = Algebra.linearMap ℤ ℝ ∘ₗ (∑ a, t a • b.coord a) := by
      refine LinearMap.ext fun y => ?_
      simp [bs_apply, LinearMap.sum_apply, Basis.coord_apply]
    have hν : (∑ a, t a • b.coord a) ≠ 0 := by
      intro h0
      apply ht
      funext a
      have h1 := LinearMap.congr_fun h0 (b a)
      simpa [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, LinearMap.sum_apply] using h1
    rw [hη]
    have := lower_bound hcj l hpos x x' htie _ hν
    linarith
  obtain ⟨c, hcli, hcb⟩ := shortDual_holds d L R (muC E) hd hLR hRdet muC_pos hlow δ hδ
  refine ⟨c, hcli, fun j => ?_⟩
  have h1 := halfTrace_holds d L G K R hLR hRdet hG.posSemidef hKG hKL hKdet (fun i => (c j i : ℝ))
  rw [htr] at h1
  have hlβ : 0 ≤ l β := by
    by_cases h0 : β = 0
    · rw [h0, map_zero]
    · refine (hpos β (fun y => ?_) h0).le
      have h2 := hG.posSemidef.dotProduct_mulVec_nonneg (fun a => bs b a y)
      rw [star_trivial] at h2
      have h3 : (fun a => bs b a y) ⬝ᵥ (G *ᵥ fun a => bs b a y) =
          (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) y y := by
        rw [← gram_expand b (β : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) y y]
        simp only [dotProduct, Matrix.mulVec, hGdef, Matrix.of_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
      linarith
  calc _ ≤ _ := h1
    _ ≤ (1 / 2) * l β * ((d : ℝ) / muC E + δ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hcb j) (by linarith)
end Formalism.MainNotions.ModuliIntegralCharts.H1.PhiCMin
