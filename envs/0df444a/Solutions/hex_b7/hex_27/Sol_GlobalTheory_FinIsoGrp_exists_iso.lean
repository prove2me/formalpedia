-- Prove2me | solution 1 for GlobalTheory.FinIsoGrp.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:53:05.433741+00:00
-- url     : https://prove2.me/submissions/b83db7cd-8141-4546-ae99-52251ddb763c

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Theorems.hex_29.hex_e8.Thm_GlobalTheory_FinIsoGrp_mem_kerU
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FinIsoGrp_exists_hom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.FinIsoGrp
open Formalism.UG
variable {R R₁ R₂ : Type} [CommRing R] [CommRing R₁] [CommRing R₂]
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
namespace GlobalTheory.FinIsoGrp
theorem _root_.solution [TopologicalSpace R] [IsTopologicalRing R] (σ : R →+* R) (σ₂ : R₂ →+* R₂) (p : R →+* R₁) (q : R →+* R₂)
    (hinj : ∀ x y, p x = p y → q x = q y → x = y) (hsurj : ∀ y, ∃ x, p x = 0 ∧ q x = y)
    (hp : ∀ x, p x = 0 → p (σ x) = 0) (hq : ∀ x, q (σ x) = σ₂ (q x))
    (J : Matrix n n R) (J' : Matrix m m R) (j : Matrix m n R₂) (j' : Matrix n m R₂) (h1 : j * j' = 1) (h2 : j' * j = 1)
    (hJ : cT σ₂ j * J'.map q * j = J.map q) :
    ∃ Φ : kerU σ p J ≃ₜ* kerU σ p J', ∀ g,
      ((Φ g).1.1 : Matrix m m R).map q * j = j * (g.1.1 : Matrix n n R).map q := by
  choose s hs1 hs2 using hsurj
  have ext : ∀ {k l : Type} (X Y : Matrix k l R), X.map p = Y.map p → X.map q = Y.map q → X = Y := by
    intro k l X Y hx hy
    ext i i'
    exact hinj _ _ (congrFun (congrFun hx i) i') (congrFun (congrFun hy i) i')
  have sp : ∀ {k l : Type} (X : Matrix k l R₂), (X.map s).map p = 0 := by
    intro k l X; ext i i'; exact hs1 _
  have sq : ∀ {k l : Type} (X : Matrix k l R₂), (X.map s).map q = X := by
    intro k l X; ext i i'; exact hs2 _
  have ep : ∀ {k l : Type} (X : Matrix k l R), (s 1 • X).map p = 0 := by
    intro k l X; ext i i'; simp [hs1]
  have eq : ∀ {k l : Type} (X : Matrix k l R), (s 1 • X).map q = X.map q := by
    intro k l X; ext i i'; simp [hs2]
  have cq : ∀ {k l : Type} (X : Matrix k l R), (cT σ X).map q = cT σ₂ (X.map q) := by
    intro k l X; ext i i'; exact hq _
  have he : s 1 * s 1 = s 1 := hinj _ _ (by simp [hs1]) (by simp [hs2])
  have hσ : σ (s 1) = s 1 := hinj _ _ (by rw [hp _ (hs1 1), hs1]) (by rw [hq, hs2, map_one])
  have hab : j.map s * j'.map s = s 1 • (1 : Matrix m m R) := by
    apply ext
    · rw [Matrix.map_mul, sp, ep, Matrix.zero_mul]
    · rw [Matrix.map_mul, sq, sq, eq, h1, Matrix.map_one _ (map_zero q) (map_one q)]
  have hba : j'.map s * j.map s = s 1 • (1 : Matrix n n R) := by
    apply ext
    · rw [Matrix.map_mul, sp, ep, Matrix.zero_mul]
    · rw [Matrix.map_mul, sq, sq, eq, h2, Matrix.map_one _ (map_zero q) (map_one q)]
  have hea : s 1 • j.map s = j.map s := ext _ _ (by rw [ep, sp]) (eq _)
  have heb : s 1 • j'.map s = j'.map s := ext _ _ (by rw [ep, sp]) (eq _)
  have hJ' : cT σ₂ j' * J.map q * j' = J'.map q := by
    calc cT σ₂ j' * J.map q * j' = cT σ₂ (j * j') * J'.map q * (j * j') := by
          rw [← hJ, cT_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, cT_one, Matrix.one_mul, Matrix.mul_one]
  have hA : cT σ (j.map s) * J' * j.map s = s 1 • J := by
    apply ext
    · rw [Matrix.map_mul, sp, ep, Matrix.mul_zero]
    · rw [Matrix.map_mul, Matrix.map_mul, cq, sq, eq, hJ]
  have hB : cT σ (j'.map s) * J * j'.map s = s 1 • J' := by
    apply ext
    · rw [Matrix.map_mul, sp, ep, Matrix.mul_zero]
    · rw [Matrix.map_mul, Matrix.map_mul, cq, sq, eq, hJ']
  obtain ⟨φ, hφc, hφ⟩ := exists_hom σ p (s 1) he hσ _ _ hab hba hea (sp j) J J' hA
  obtain ⟨ψ, hψc, hψ⟩ := exists_hom σ p (s 1) he hσ _ _ hba hab heb (sp j') J' J hB
  have fq : ∀ g, ((φ g).1.1 : Matrix m m R).map q = j * (g.1.1 : Matrix n n R).map q * j' := by
    intro g
    rw [hφ, Matrix.map_add _ (map_add q), Matrix.map_mul, Matrix.map_mul, sq, sq, Matrix.map_sub _ (map_sub q),
      Matrix.map_one _ (map_zero q) (map_one q), Matrix.map_one _ (map_zero q) (map_one q), Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, h1]
    abel
  have gq : ∀ g, ((ψ g).1.1 : Matrix n n R).map q = j' * (g.1.1 : Matrix m m R).map q * j := by
    intro g
    rw [hψ, Matrix.map_add _ (map_add q), Matrix.map_mul, Matrix.map_mul, sq, sq, Matrix.map_sub _ (map_sub q),
      Matrix.map_one _ (map_zero q) (map_one q), Matrix.map_one _ (map_zero q) (map_one q), Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, h2]
    abel
  have l : ∀ g, ψ (φ g) = g := by
    intro g
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    apply ext
    · rw [(mem_kerU σ p J _).1 (ψ (φ g)).2, (mem_kerU σ p J _).1 g.2]
    · rw [gq, fq]
      calc j' * (j * (g.1.1 : Matrix n n R).map q * j') * j = (j' * j) * (g.1.1 : Matrix n n R).map q * (j' * j) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  have r : ∀ g, φ (ψ g) = g := by
    intro g
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    apply ext
    · rw [(mem_kerU σ p J' _).1 (φ (ψ g)).2, (mem_kerU σ p J' _).1 g.2]
    · rw [fq, gq]
      calc j * (j' * (g.1.1 : Matrix m m R).map q * j) * j' = (j * j') * (g.1.1 : Matrix m m R).map q * (j * j') := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  refine ⟨{ toFun := φ, invFun := ψ, left_inv := l, right_inv := r, map_mul' := map_mul φ,
            continuous_toFun := hφc, continuous_invFun := hψc }, fun g => ?_⟩
  show ((φ g).1.1 : Matrix m m R).map q * j = _
  rw [fq, Matrix.mul_assoc, h2, Matrix.mul_one]
end GlobalTheory.FinIsoGrp
