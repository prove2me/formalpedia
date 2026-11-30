-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellOff.cell_scalar_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:39:04.600385+00:00
-- url     : https://prove2.me/submissions/38330c21-8c61-4ac2-92c7-972dadd1ea30

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Theorems.hex_ed.hex_70.Thm_GlobalTheory_CompanionTheory_CellOff_intertwining_zero_central
import Theorems.hex_da.hex_50.Thm_GlobalTheory_CompanionTheory_CellOff_twoChar_apply
import Theorems.hex_af.hex_2a.Thm_GlobalTheory_CompanionTheory_CellOff_sizes
import Theorems.hex_43.hex_d2.Thm_GlobalTheory_CompanionTheory_CellOff_absPow_half
import Theorems.hex_b3.hex_e4.Thm_GlobalTheory_CompanionTheory_CellOff_norm_absPow_half_lt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f8.hex_05.Thm_GlobalTheory_CellScalarTwo_det_relProj
import Theorems.hex_34.hex_53.Thm_GlobalTheory_CellScalarTwo_modExp_false
import Theorems.hex_76.hex_6f.Thm_GlobalTheory_CellScalarTwo_modExp_true
import Theorems.hex_b7.hex_34.Thm_GlobalTheory_CellScalarTwo_scalar_comm
import Theorems.hex_18.hex_82.Thm_GlobalTheory_CellScalarTwo_scalar_mem
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellScalarTwo
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellOff
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : ℕ}
namespace GlobalTheory.CompanionTheory.CellOff
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (χ₁ χ₂ : kˣ →* ℂˣ)
    (u₁ : IsUnitaryChar χ₁) (u₂ : IsUnitaryChar χ₂)
    (B : SizeMatrix (Two (Fin a) (Fin b)) (Two (Fin a) (Fin b)))
    (f : ∀ i, (Σ j, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) i)
    (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) j)
    (hc : B.1 false true ≠ 0) (hz : B.1 false false + B.1 true true ≠ 0) (s : kˣ)
    (hs : GlobalTheory.SplitWeil.nabs k s < 1)
    (ρ : Representation ℂ (Levi k (Two (Fin a) (Fin b))) W)
    (hρ : ∀ y v, ρ y v = ((twoChar χ₁ χ₂ (Fin a) (Fin b) y : ℂˣ) : ℂ) • v)
    (φ : (cellFunctor f g ρ).IntertwiningMap ρ) : φ.toLinearMap = 0 := by
  classical
  obtain ⟨sv, hsvT, hsvF⟩ : ∃ sv : Bool → kˣ, sv true = 1 ∧ sv false = s := ⟨fun j => cond j 1 s, rfl, rfl⟩
  obtain ⟨x, hxj⟩ : ∃ x : Levi k (Two (Fin a) (Fin b)),
      ∀ j, x j = GeneralLinearGroup.scalar (Two (Fin a) (Fin b) j) (sv j) := ⟨fun j => _, fun j => rfl⟩
  have hx : x ∈ relParab k g := scalar_mem g sv x hxj
  have hcomm : ∀ y, y * x = x * y := scalar_comm sv x hxj
  have hδ : ∀ (C : Bool → Bool → Type) [∀ i j, Fintype (C i j)] [∀ i j, DecidableEq (C i j)]
      (Q : ∀ i, Levi k (C i)) (t : Bool → Bool → kˣ),
      (∀ i j, GeneralLinearGroup.det (Q i j) = t i j ^ Fintype.card (C i j)) →
      relDeltaHalf k C Q = ∏ i, ∏ j, absPow k (↑(modExp (C i) j) / 2) (t i j ^ Fintype.card (C i j)) := by
    intro C _ _ Q t hQ
    show (∏ i, (GlobalTheory.SmGL.deltaHalf k (C i)).comp (Pi.evalMonoidHom (fun i => Levi k (C i)) i)) Q = _
    rw [MonoidHom.finsetProd_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    show (∏ j, (GlobalTheory.SmGL.detChar (C i j) (absPow k (↑(modExp (C i) j) / 2))).comp
      (Pi.evalMonoidHom (fun j => GL (C i j) k) j)) (Q i) = _
    rw [MonoidHom.finsetProd_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    show absPow k (↑(modExp (C i) j) / 2) (GeneralLinearGroup.det (Q i j)) = _
    rw [hQ]
  have h1 : relDeltaHalf k (fun j i => Fin (B.1 i j)) (relProj k g ⟨x, hx⟩) = 1 := by
    rw [hδ (fun j i => Fin (B.1 i j)) (relProj k g ⟨x, hx⟩) (fun j _ => sv j)
      (fun j i => det_relProj g sv x hxj hx j i)]
    simp only [Fintype.prod_bool, hsvT, hsvF, one_pow, map_one, _root_.one_zpow, one_mul, mul_one, absPow_half,
      modExp_false, modExp_true, Fintype.card_fin]
    rw [← _root_.zpow_add]
    convert zpow_zero (absPow k (1 / 2) s) using 2
    push_cast
    ring
  have h2 : relDeltaHalf k (fun i j => Fin (B.1 i j))
      (swapBlocks k (fun i j => Fin (B.1 i j)) (relProj k g ⟨x, hx⟩)) =
      absPow k (1 / 2) s ^ (((B.1 true true * B.1 true false + B.1 false true * B.1 false false : ℕ)) : ℤ) := by
    rw [hδ (fun i j => Fin (B.1 i j)) (swapBlocks k (fun i j => Fin (B.1 i j)) (relProj k g ⟨x, hx⟩)) (fun _ j => sv j) (fun i j => det_relProj g sv x hxj hx j i)]
    simp only [Fintype.prod_bool, hsvT, hsvF, one_pow, map_one, _root_.one_zpow, one_mul, mul_one, absPow_half,
      modExp_false, modExp_true, Fintype.card_fin]
    rw [← _root_.zpow_add]
    congr 1
    all_goals (push_cast; ring)
  have hτ : ∀ z, ‖((twoChar χ₁ χ₂ (Fin a) (Fin b) z : ℂˣ) : ℂ)‖ = 1 := by
    intro z
    rw [twoChar_apply, Units.val_mul, norm_mul, u₁ _, u₂ _, one_mul]
  obtain ⟨e1, e2, e3, e4⟩ := sizes B
  have hBeq : B.1 true false = B.1 false true := by omega
  have hN : B.1 true true * B.1 true false + B.1 false true * B.1 false false ≠ 0 := by
    have hr : B.1 true true * B.1 false true + B.1 false true * B.1 false false =
        B.1 false true * (B.1 false false + B.1 true true) := by ring
    rw [hBeq, hr]
    exact Nat.mul_ne_zero hc hz
  have hu := norm_absPow_half_lt hs
  refine intertwining_zero_central f g ρ (fun y => twoChar χ₁ χ₂ (Fin a) (Fin b) y) hρ φ x hx hcomm _ (hρ x) ?_
  rw [h1, h2, one_mul]
  intro h
  rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val] at h
  have hn := congrArg (fun z : ℂ => ‖z‖) h
  rw [norm_mul, norm_inv, norm_zpow, hτ, hτ, mul_one, zpow_natCast, inv_eq_one] at hn
  exact (pow_lt_one₀ hu.1.le hu.2 hN).ne hn
end GlobalTheory.CompanionTheory.CellOff
