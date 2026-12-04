-- Prove2me | solution 1 for GlobalTheory.PerfdLat.OmegaProj.exists_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:56:49.933484+00:00
-- url     : https://prove2.me/submissions/bf266233-f201-4b0d-a34c-a80a6a4c2e99

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidLatticeSurjectiveProjection
import Theorems.hex_f5.hex_a7.Thm_GlobalTheory_PerfdLat_OmegaProj_xi_regular
import Theorems.hex_8c.hex_26.Thm_GlobalTheory_PerfdLat_OmegaProj_frobenius_xi_regular
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_PerfdLat_OmegaProj_theta_mu
import Theorems.hex_ba.hex_52.Thm_GlobalTheory_PerfdLat_OmegaProj_theta_muN_one
import Theorems.hex_ee.hex_9b.Thm_GlobalTheory_PerfdLat_OmegaProj_exists_smul_dual
import Theorems.hex_81.hex_3c.Thm_P2M_GlobalTheory_PerfdLat_OmegaProj_exists_smul_dual__169f675638ac
import Theorems.hex_45.hex_74.Thm_GlobalTheory_PerfdLat_OmegaProj_exists_du_eq
import Theorems.hex_5d.hex_13.Thm_GlobalTheory_PerfdLat_OmegaProj_eq_zero_of_du
import Theorems.hex_c9.hex_2e.Thm_GlobalTheory_PerfdLat_OmegaProj_sum_coord_mul
import Theorems.hex_50.hex_be.Thm_P2M_GlobalTheory_PerfdLat_OmegaProj_du___29311e721bbf
import Theorems.hex_c1.hex_e1.Thm_GlobalTheory_PerfdLat_OmegaProj_sum_mul_coord_dual
import Theorems.hex_c9.hex_a1.Thm_GlobalTheory_PerfdLat_OmegaProj_unit_mul_apply_al
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_18.hex_49.Thm_GlobalTheory_MemLoc_Model_theta_mu
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_bd.hex_07.Thm_GlobalTheory_PerfdLat_H_zero
import Theorems.hex_d5.hex_7f.Thm_GlobalTheory_PerfdLat_PrismData_mem_Fil
import Theorems.hex_87.hex_26.Thm_GlobalTheory_PerfdLat_PrismData_toLie_surjective
import Theorems.hex_a3.hex_62.Thm_GlobalTheory_PerfdLat_b_apply
import Theorems.hex_a8.hex_5b.Thm_GlobalTheory_PerfdLat_b_eq_unit_smul_alDual
import Theorems.hex_a4.hex_0a.Thm_GlobalTheory_PerfdLat_isSMulRegular_zeta_sub_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
set_option autoImplicit false
noncomputable section
open GlobalTheory.PerfdLat.OmegaProj
namespace GlobalTheory.PerfdLat.OmegaProj
theorem _root_.solution (p : ℕ) [Fact p.Prime] (D : PrismData p) (S : CycPerfd p) (G : PDivGroup p S.R)
    (c : ConstTate (eps S) G) (hω : Module.IsReflexive S.R G.dual.omega) :
    ∃ pr : H D c 0 →ₗ[S.R] G.dual.omega, Function.Surjective pr ∧
      (∀ x : H D c 0, (zeta S.ε 1 - 1) • pr x = c.al (x : Fin G.height → S.R)) ∧
      ∀ x : H D c 0, pr x = 0 ↔ (x : Fin G.height → S.R) ∈ LinearMap.range c.alDual := by
  obtain ⟨u, hu⟩ := GlobalTheory.PerfdLat.b_eq_unit_smul_alDual p D S
  have hb := (hu G c).1
  have hb' := (hu G.dual c.dual).1
  have hπ : IsSMulRegular S.R (zeta S.ε 1 - 1) := by simpa using isSMulRegular_zeta_sub_one S 0
  let F : H D c 0 →ₗ[S.R] Module.Dual S.R G.dual.Lie :=
    (Module.Dual.eval S.R G.dual.omega) ∘ₗ c.al ∘ₗ (H D c 0).subtype
  have hF : ∀ x y, F x y = y (c.al (x : Fin G.height → S.R)) := fun _ _ => rfl
  have hH : ∀ x : H D c 0, ∃ (k : Fin G.height → Ainf p S.R) (m : D.Cov G),
      piMap frobenius _ k = coord D c m ∧ (x : Fin G.height → S.R) = piMap (fontaineTheta S.R p) _ k := by
    intro x
    have hx : (x : Fin G.height → S.R) ∈ thetaK D c 1 := by rw [← H_zero]; exact x.2
    obtain ⟨k, hk, hx⟩ := hx
    obtain ⟨m, hm⟩ := (mem_K_succ D c 0 k).1 hk
    exact ⟨k, m, hm.symm, hx.symm⟩
  have hval : ∀ (k : Fin G.height → Ainf p S.R) (m : D.Cov G), piMap frobenius _ k = coord D c m →
      ∀ m' : D.Cov G.dual, (u : S.R) * (D.toLie G.dual m') (c.al (piMap (fontaineTheta S.R p) _ k)) =
        (zeta S.ε 1 - 1) * fontaineTheta S.R p (phiInv p S.R (D.du S G.dual (D.φ S G.dual.dual m') m)) := by
    intro k m hk m'
    rw [unit_mul_apply_al D c u hb', ← theta_muN_one, ← map_mul, ← sum_mul_coord_dual D c k m hk, map_sum]
    simp only [piMap_apply, map_mul]
  have hdiv : ∀ x y, ∃ r, (zeta S.ε 1 - 1) * r = F x y := by
    intro x y
    obtain ⟨k, m, hk, hx⟩ := hH x
    obtain ⟨m', rfl⟩ := D.toLie_surjective G.dual y
    refine ⟨(↑u⁻¹ : S.R) * fontaineTheta S.R p (phiInv p S.R (D.du S G.dual (D.φ S G.dual.dual m') m)), ?_⟩
    rw [hF, hx, mul_left_comm, ← hval k m hk m', ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨Ψ, hΨ⟩ := exists_smul_dual₂ hπ F hdiv
  let e := Module.evalEquiv S.R G.dual.omega
  have he : ∀ w y, e w y = y w := fun _ _ => rfl
  have hΨ0 : ∀ x, Ψ x = 0 ↔ ∀ y : G.dual.Lie, y (c.al (x : Fin G.height → S.R)) = 0 := fun x =>
    ⟨fun h y => by rw [← hF, ← hΨ, h, LinearMap.zero_apply, mul_zero],
      fun h => LinearMap.ext fun y => hπ.right_eq_zero_of_smul (by rw [smul_eq_mul, hΨ, hF, h])⟩
  refine ⟨e.symm.toLinearMap ∘ₗ Ψ, ?_, ?_, ?_⟩
  · intro w
    let γ : D.Cov G.dual →ₛₗ[fontaineTheta S.R p] S.R := (u : S.R) • ((e w).comp (D.toLie G.dual))
    have hγ : ∀ m', γ m' = (u : S.R) * e w (D.toLie G.dual m') := fun _ => rfl
    obtain ⟨s, hs⟩ := Module.projective_def'.1 (D.projective S G.dual.dual)
    choose a ha using fun q : D.Cov G.dual => S.surj (γ q)
    let l : Module.Dual (Ainf p S.R) (D.Cov G.dual) := Finsupp.linearCombination (Ainf p S.R) a ∘ₗ s
    have hl : ∀ m', fontaineTheta S.R p (l m') = γ m' := by
      intro m'
      have h1 : Finsupp.linearCombination (Ainf p S.R) id (s m') = m' := LinearMap.congr_fun hs m'
      conv_rhs => rw [← h1]
      simp only [l, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
        map_smulₛₗ, smul_eq_mul, map_mul, ha, id]
    obtain ⟨f, hf⟩ := exists_du_eq D l
    have hdivf : ∀ y, ∃ r, frobenius (xi S.ε) * r = (D.du S G.dual).toLinearMap.flip (D.φ S G.dual f) y := by
      intro y
      obtain ⟨x', hx'⟩ := D.exists_φ_eq S G.dual.dual y
      have hfil : D.toLie G.dual x' = 0 := (D.mem_Fil G.dual x').2 ⟨y, hx'⟩
      have h1 : l x' ∈ Ideal.span {xi S.ε} := by
        rw [← S.ker_eq, RingHom.mem_ker, hl, hγ, hfil, map_zero, mul_zero]
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h1
      refine ⟨frobenius r, frobenius_xi_regular S ?_⟩
      change frobenius (xi S.ε) • (frobenius (xi S.ε) * frobenius r) =
        frobenius (xi S.ε) • D.du S G.dual y (D.φ S G.dual f)
      rw [← LinearMap.smul_apply, ← map_smul, ← hx', du_φ D c, hf, ← hr, map_mul, smul_eq_mul]
      ring
    obtain ⟨g2, hg2⟩ := exists_smul_dual (frobenius_xi_regular S) _ hdivf
    obtain ⟨m, hm⟩ := exists_du_eq D g2
    have hφf : D.φ S G.dual f = frobenius (xi S.ε) • m := by
      rw [← sub_eq_zero]
      refine eq_zero_of_du D _ fun y => ?_
      rw [map_sub, map_smul, hm, smul_eq_mul, hg2]
      exact sub_self _
    let k : Fin G.height → Ainf p S.R := piMap (phiInv p S.R) _ (coord D c m)
    have hk : piMap frobenius _ k = coord D c m := funext fun j => Dieudonne.frobenius_phiInv _
    let x : H D c 0 := ⟨piMap (fontaineTheta S.R p) _ k, by
      rw [H_zero]; exact ⟨k, (mem_K_succ D c 0 k).2 ⟨m, hk.symm⟩, rfl⟩⟩
    have hΨx : Ψ x = e w := by
      refine LinearMap.ext fun y => hπ ?_
      obtain ⟨m', rfl⟩ := D.toLie_surjective G.dual y
      simp only [smul_eq_mul]
      rw [hΨ, hF]
      apply u.isUnit.mul_left_cancel
      have h5 : D.du S G.dual (D.φ S G.dual.dual m') m = frobenius (D.du S G.dual m' f) := by
        refine frobenius_xi_regular S ?_
        change frobenius (xi S.ε) * D.du S G.dual (D.φ S G.dual.dual m') m =
          frobenius (xi S.ε) * frobenius (D.du S G.dual m' f)
        rw [← smul_eq_mul _ (D.du S G.dual _ m), ← map_smul, ← hφf, du_φ D c]
      have h6 := hval k m hk m'
      change (u : S.R) * (D.toLie G.dual m') (c.al (piMap (fontaineTheta S.R p) _ k)) = _
      rw [h6, h5, Dieudonne.phiInv_frobenius, hf, hl, hγ]
      ring
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, hΨx]
    exact e.symm_apply_apply w
  · intro x
    apply e.injective
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, e.apply_symm_apply]
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, hΨ, hF, he]
  · intro x
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, hΨ0]
    constructor
    · intro h0
      obtain ⟨k, m, hk, hx⟩ := hH x
      have hθ : ∀ m' : D.Cov G.dual,
          fontaineTheta S.R p (phiInv p S.R (D.du S G.dual (D.φ S G.dual.dual m') m)) = 0 := by
        intro m'
        have h1 := hval k m hk m'
        rw [← hx, h0, mul_zero] at h1
        exact hπ.right_eq_zero_of_smul h1.symm
      let l1 : Module.Dual (Ainf p S.R) (D.Cov G.dual) :=
        { toFun := fun m' => phiInv p S.R (D.du S G.dual (D.φ S G.dual.dual m') m)
          map_add' := fun a b => by simp only [map_add, LinearMap.add_apply]
          map_smul' := fun a b => by
            simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, Dieudonne.phiInv_frobenius,
              RingHom.id_apply] }
      obtain ⟨l2, hl2⟩ := exists_smul_dual (xi_regular S) l1 fun m' => by
        have h1 : phiInv p S.R (D.du S G.dual (D.φ S G.dual.dual m') m) ∈ Ideal.span {xi S.ε} := by
          rw [← S.ker_eq]; exact hθ m'
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h1
        exact ⟨r, by rw [mul_comm]; exact hr⟩
      obtain ⟨n, hn⟩ := exists_du_eq D l2
      have hm : m = D.φ S G.dual n := by
        rw [← sub_eq_zero]
        refine eq_zero_of_du D _ fun y => (frobenius_xi_regular S).right_eq_zero_of_smul ?_
        obtain ⟨x', hx'⟩ := D.exists_φ_eq S G.dual.dual y
        rw [← LinearMap.smul_apply, ← map_smul, ← hx', map_sub, du_φ D c, hn]
        have h2 : D.du S G.dual (D.φ S G.dual.dual x') m = frobenius (xi S.ε * l2 x') := by
          rw [hl2]; exact (Dieudonne.frobenius_phiInv _).symm
        rw [h2, map_mul, sub_self]
      have hk' : k = coord D c n := by
        funext j
        apply Dieudonne.frobenius_injective
        have h3 := congrFun hk j
        rw [hm, coord_φ] at h3
        simpa using h3
      refine ⟨(u : S.R) • D.toLie G n, ?_⟩
      rw [map_smul, ← hb, hx, hk']
      rfl
    · rintro ⟨w, hw⟩ y
      obtain ⟨n, rfl⟩ := D.toLie_surjective G w
      obtain ⟨m', rfl⟩ := D.toLie_surjective G.dual y
      have h1 := unit_mul_apply_al D c u hb' m' (x : Fin G.height → S.R)
      have h3 : ∀ j, (u : S.R) * (x : Fin G.height → S.R) j = fontaineTheta S.R p (coord D c n j) := fun j => by
        rw [← b_apply, hb, Pi.smul_apply, smul_eq_mul, hw]
      have h2 : (u : S.R) * ∑ j, (x : Fin G.height → S.R) j * fontaineTheta S.R p (coord D c.dual m' j) = 0 := by
        rw [Finset.mul_sum]
        simp only [← mul_assoc, h3, ← map_mul]
        rw [← map_sum, sum_coord_mul D c, map_mul, theta_mu, zero_mul]
      rw [← h1] at h2
      exact u.isUnit.mul_right_eq_zero.1 (u.isUnit.mul_right_eq_zero.1 h2)
end GlobalTheory.PerfdLat.OmegaProj
