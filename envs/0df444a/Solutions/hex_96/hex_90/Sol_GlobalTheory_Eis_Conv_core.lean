-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:39:06.900282+00:00
-- url     : https://prove2.me/submissions/85258d7e-7f8c-4715-bd1b-38484d51bf95

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_1a.hex_35.Thm_GlobalTheory_Eis_Conv_val_uni
import Theorems.hex_de.hex_86.Thm_GlobalTheory_Eis_Conv_uni_add
import Theorems.hex_c7.hex_c4.Thm_GlobalTheory_Eis_Conv_blk_mul_uni
import Theorems.hex_29.hex_37.Thm_GlobalTheory_Eis_Conv_val_cti
import Theorems.hex_3f.hex_03.Thm_GlobalTheory_Eis_Conv_mem_upper
import Theorems.hex_27.hex_c8.Thm_GlobalTheory_Eis_Conv_uni_mem
import Theorems.hex_ae.hex_1c.Thm_GlobalTheory_Eis_Conv_blk_mem
import Theorems.hex_99.hex_71.Thm_GlobalTheory_Eis_Conv_exists_decomp
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_6e.hex_c9.Thm_GlobalTheory_Eis_Conv_Bdd_mul
import Theorems.hex_1c.hex_ef.Thm_GlobalTheory_Eis_Conv_Bdd_const
import Theorems.hex_55.hex_11.Thm_GlobalTheory_Eis_Conv_bdd_matrix
import Theorems.hex_08.hex_49.Thm_GlobalTheory_Eis_Conv_Bdd_entries
import Theorems.hex_c0.hex_9a.Thm_GlobalTheory_Eis_Conv_bdd_units
import Theorems.hex_fa.hex_77.Thm_GlobalTheory_Eis_Conv_mem_rat
import Theorems.hex_b2.hex_9f.Thm_GlobalTheory_Eis_Conv_uni_rat
import Theorems.hex_e7.hex_c1.Thm_GlobalTheory_Eis_Conv_blk_rat
import Theorems.hex_de.hex_d9.Thm_GlobalTheory_Eis_Conv_cayley_rat
import Theorems.hex_8d.hex_07.Thm_GlobalTheory_Eis_Conv_cti_rat
import Theorems.hex_09.hex_b0.Thm_GlobalTheory_Eis_Conv_exists_card_le
import Theorems.hex_d7.hex_0a.Thm_GlobalTheory_Eis_Conv_continuous_uni
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_Eis_Conv_continuous_cti
import Theorems.hex_2b.hex_1f.Thm_GlobalTheory_Eis_Conv_cti_dg
import Theorems.hex_f3.hex_27.Thm_GlobalTheory_Eis_Conv_det_dg
import Theorems.hex_fc.hex_43.Thm_GlobalTheory_Eis_Conv_det_cti
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_f7.hex_bc.Thm_GlobalTheory_Doubling_continuous_blkGL
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
variable [Nontrivial A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [Invertible (2 : A)]
namespace GlobalTheory.Eis.Conv
theorem _root_.solution (j : E →+* A) (e : n ⊕ n ≃ ι) {σ : A →+* A} (hσc : Continuous σ) (hσ : ∀ x, σ (σ x) = x)
    (hσj : ∀ x ∈ j.range, σ x ∈ j.range) {s : Aˣ} (hs : σ s.1 = s.1) {ν : Aˣ →* ℝ≥0} (hν : Continuous ν)
    (hνσ : ∀ x, ν (Units.map σ.toMonoidHom x) = ν x) (hνj : ∀ x : Aˣ, x.1 ∈ j.range → ν x = 1) {b : ℝ} (hb : 0 < b)
    (hνs : (ν s : ℝ) = b⁻¹)
    (hD : ∀ Ω : Set A, IsCompact Ω → {x : E | j x ∈ Ω}.Finite ∧
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ ω ∈ Ω, ∀ x : E, j x = s.1 ^ m * ω → x = 0)
    (hR : ∃ Ω : Set A, IsCompact Ω ∧ ∀ β : GL n A, ∃ (δ : GL n E) (l : n → ℤ) (c : GL n A),
      (∀ i k, c.1 i k ∈ Ω ∧ c⁻¹.1 i k ∈ Ω) ∧ δ.1.map j * β.1 = diagonal (fun i => (s ^ l i).1) * c.1)
    (hC : ∃ (Ω : Set A) (C : ℝ), IsCompact Ω ∧ ∀ m : n → ℕ, ∃ Y : Finset (Matrix n n A),
      (Y.card : ℝ) ≤ C * ∏ i, b ^ (Fintype.card n * m i) ∧ ∀ S : Matrix n n A, cT σ S = -S → ∃ S₀ : Matrix n n E, ∃ y ∈ Y,
        ∃ ω : Matrix n n A, (∀ i k, ω i k ∈ Ω) ∧
          S = S₀.map j + y + diagonal (fun i => s.1 ^ m i) * ω * diagonal (fun i => s.1 ^ m i))
    {U : GL n A} (hU : cT σ U.1 = U.1) (hUj : U ∈ (bc j).range) {Q : Type} {p k : Q → GL ι A}
    (hp : ∀ q, p q ∈ UJ σ (dblGram e U.1)) (hp' : ∀ q, KeepsDiag e (p q).1) (hk : Bdd k)
    (hγ : ∀ q, p q * k q ∈ (bc j).range)
    (hi : ∀ q q', p q' * k q' * (p q * k q)⁻¹ ∈ stabGL (diagSub A e) → q = q') :
    ∃ (C : ℝ) (m : Q → n → ℕ), (∀ q (x : Aˣ), x.1 = (leviMat e (p q).1).det → (ν x : ℝ) ≤ C * ∏ i, (b ^ m q i)⁻¹) ∧
      ∀ (μ : n → ℕ) (T : Finset Q), (∀ q ∈ T, m q = μ) → (T.card : ℝ) ≤ C * ∏ i, b ^ (Fintype.card n * μ i) := by
  classical
  have hcc : ∀ X : Matrix n n A, cT σ (cT σ X) = X := fun X => by ext i j; exact hσ _
  choose β S hS hα hdec using fun q => exists_decomp e hσ hU (hp q) (hp' q)
  obtain ⟨Ω₁, hΩ₁, hR⟩ := hR
  choose δ l c hc hred using fun q => hR (β q)
  replace hred : ∀ q, bc j (δ q) * β q = dg s (l q) * c q := fun q => Units.ext (hred q)
  have hcb : Bdd c := bdd_units (bdd_matrix hΩ₁ fun q i k => (hc q i k).1) (bdd_matrix hΩ₁ fun q i k => (hc q i k).2)
  set w₁ : Q → GL ι A := fun q => blkGL e (cti σ (c q) * U, c q) * cayley e * k q with hw₁
  have hw₁b : Bdd w₁ := (((((hcb.map (continuous_cti hσc)).mul (Bdd.const U)).prod hcb).map
    (continuous_blkGL e)).mul (Bdd.const _)).mul hk
  set L : Q → GL ι A := fun q => blkGL e (cti σ (bc j (δ q)), bc j (δ q)) * blkGL e (1, U) with hL
  have hLj : ∀ q, L q * cayley e * (p q * k q) ∈ (bc j).range := fun q =>
    mul_mem (mul_mem (mul_mem (blk_rat j e (cti_rat j hσj ⟨_, rfl⟩) ⟨_, rfl⟩) (blk_rat j e (one_mem _) hUj))
      (cayley_rat j e)) (hγ q)
  set S' : Q → Matrix n n A := fun q => (cti σ (bc j (δ q))).1 * S q * (bc j (δ q))⁻¹.1 with hS'
  have hS'' : ∀ q, cT σ (S' q) = -S' q := fun q => by
    simp only [hS', val_cti, _root_.Formalism.UG.cT_mul, hcc, hS, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have h1 : ∀ q, L q * cayley e * (p q * k q) = uni e (S' q) * blkGL e ((dg s (l q))⁻¹, dg s (l q)) * w₁ q := fun q => by
    calc _ = blkGL e (cti σ (bc j (δ q)), bc j (δ q)) * (blkGL e (1, U) * cayley e * p q) * k q := by
          simp only [hL, mul_assoc]
      _ = uni e (S' q) * (blkGL e (cti σ (bc j (δ q)), bc j (δ q)) * blkGL e (cti σ (β q) * U, β q)) * cayley e * k q := by
          rw [hdec, ← mul_assoc, ← mul_assoc, blk_mul_uni, mul_assoc (uni e _)]
      _ = _ := by
          rw [← map_mul, Prod.mk_mul_mk, ← mul_assoc (cti σ _), ← map_mul, hred, map_mul (cti σ), cti_dg hs,
            mul_assoc _ (cti σ _), ← Prod.mk_mul_mk, map_mul]
          simp only [hw₁, mul_assoc]
  clear_value w₁ S'
  obtain ⟨Ω₂, hΩ₂, hw₂⟩ := (hw₁b.map Units.continuous_val).entries
  obtain ⟨m₀, hm₀⟩ := (hD Ω₂ hΩ₂).2
  have hl : ∀ q i, l q i ≤ m₀ := fun q i => by
    by_contra! hlt
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := l q i) (by omega)
    have h2 : ∀ x, (L q * cayley e * (p q * k q)).1 (e (.inr i)) x = 0 := fun x => by
      obtain ⟨y, hy⟩ := (mem_rat j).1 (hLj q) (e (.inr i)) x
      have h3 : j y = s.1 ^ m * (w₁ q).1 (e (.inr i)) x := by
        rw [hy, h1, Units.val_mul, Units.val_mul, val_uni, val_blkGL, blkMat, submatrix_mul_equiv, fromBlocks_multiply,
          mul_apply, ← e.sum_comp]
        simp [dg, diagonal_apply, hm]
      rw [← hy, hm₀ m (by omega) _ (hw₂ q _ _) y h3, map_zero]
    have := (isUnit_iff_isUnit_det _).1 (L q * cayley e * (p q * k q)).isUnit
    rw [det_eq_zero_of_row_eq_zero _ h2] at this
    exact not_isUnit_zero this
  set m : Q → n → ℕ := fun q i => (m₀ - l q i).toNat with hm
  have hlm : ∀ q i, l q i = m₀ - m q i := fun q i => by have := hl q i; simp only [hm]; omega
  obtain ⟨Ω₃, C, hΩ₃, hC⟩ := hC
  choose Y hY hC using hC
  choose S₀ y hy ω hω hcov using fun q => hC (m q) (S' q) (hS'' q)
  set w : Q → GL ι A := fun q => uni e ((s.1 ^ m₀ * s.1 ^ m₀) • ω q) * w₁ q with hw
  have hwb : Bdd w := (((bdd_matrix hΩ₃ hω).map (continuous_const_smul _)).map (continuous_uni e)).mul hw₁b
  set Z : Q → GL ι A := fun q => uni e ((-S₀ q).map j) * (L q * cayley e * (p q * k q)) with hZ
  have h4 : ∀ q, Z q = uni e (y q) * blkGL e ((dg s fun i => m₀ - m q i)⁻¹, dg s fun i => m₀ - m q i) * w q := fun q => by
    have h5 : ∀ i, (s ^ ((m₀ : ℤ) - m q i))⁻¹.1 * s.1 ^ m₀ = s.1 ^ m q i := fun i => by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast,
        ← _root_.zpow_neg, ← _root_.zpow_add]
      congr 2; ring
    simp only [hZ, hw]
    rw [h1, ← mul_assoc, ← mul_assoc, ← uni_add, ← mul_assoc, mul_assoc (uni e (y q)), blk_mul_uni, ← mul_assoc,
      ← uni_add, show l q = fun i => (m₀ : ℤ) - m q i from funext (hlm q), hcov]
    congr 3
    ext i k
    change _ = y q i k + (diagonal (fun i => (s ^ ((m₀ : ℤ) - m q i))⁻¹.1) * ((s.1 ^ m₀ * s.1 ^ m₀) • ω q) *
      diagonal (fun i => (s ^ ((m₀ : ℤ) - m q i))⁻¹.1)) i k
    simp only [Matrix.add_apply, map_apply, Matrix.neg_apply, map_neg, mul_diagonal, diagonal_mul, Matrix.smul_apply,
      smul_eq_mul, ← h5]
    ring
  have hZi : Function.Injective Z := fun q q' h => by
    have h6 : ∀ q, uni e ((-S₀ q).map j) * L q ∈ upper e := fun q =>
      mul_mem (uni_mem e _) (mul_mem (blk_mem e _ _) (blk_mem e _ _))
    refine hi q q' ?_
    convert (mem_upper e).1 (mul_mem (inv_mem (h6 q')) (h6 q)) using 1
    simp only [hZ] at h
    generalize p q * k q = g at *
    generalize p q' * k q' = g' at *
    rw [mul_inv_eq_iff_eq_mul]
    calc g' = (cayley e)⁻¹ * (uni e ((-S₀ q').map j) * L q')⁻¹ * (uni e ((-S₀ q').map j) * (L q' * cayley e * g')) := by
          group
      _ = _ := by rw [← h]; group
  obtain ⟨N, hN⟩ := exists_card_le j (fun Ω h => (hD Ω h).1) (Z := Z) (fun q => mul_mem (uni_rat j e _) (hLj q)) hZi hwb
  have hdet : Continuous (GeneralLinearGroup.det : GL n A → Aˣ) := Units.continuous_iff.2
    ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩
  obtain ⟨K, hK, hcK⟩ := (((hcb.map continuous_inv).map hdet).map hν).map NNReal.continuous_coe
  obtain ⟨B, hB⟩ := hK.bddAbove
  have hνd : ∀ g ∈ (bc (n := n) j).range, ν (GeneralLinearGroup.det g) = 1 := by
    rintro _ ⟨x, rfl⟩
    exact hνj _ ⟨x.1.det, j.map_det _⟩
  refine ⟨max (B * b ^ (m₀ * Fintype.card n)) (N * C), m, fun q x hx => ?_, fun μ T hT => ?_⟩
  · have h7 : x = GeneralLinearGroup.det (cti σ (β q) * U) := Units.ext (by rw [hx, hα]; rfl)
    have h8 : β q = (bc j (δ q))⁻¹ * (dg s (l q) * c q) := by rw [← hred, inv_mul_cancel_left]
    have h9 : (ν x : ℝ) = ν (GeneralLinearGroup.det (c q)⁻¹) * ∏ i, b ^ l q i := by
      rw [h7, map_mul, map_mul, hνd U hUj, mul_one, det_cti, hνσ, h8]
      simp only [_root_.mul_inv_rev, map_mul, map_inv, inv_inv, hνd _ ⟨δ q, rfl⟩, mul_one, det_dg, map_prod, map_zpow₀,
        map_zpow]
      push_cast
      simp only [hνs, _root_.inv_zpow, Finset.prod_inv_distrib, inv_inv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [h9, mul_assoc]
    refine mul_le_mul (hB (hcK q)) (le_of_eq ?_) (by positivity) ((NNReal.coe_nonneg _).trans (hB (hcK q)))
    simp only [hlm, zpow_sub₀ hb.ne', zpow_natCast, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, pow_mul]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have h10 : T.card ≤ N * (Y μ).card := Finset.card_le_mul_card_image_of_maps_to
      (fun q hq => hT q hq ▸ hy q) N fun z _ => hN (uni e z * blkGL e ((dg s fun i => m₀ - μ i)⁻¹, dg s fun i => m₀ - μ i)) _
        fun q hq => by rw [h4, (Finset.mem_filter.1 hq).2, hT q (Finset.mem_filter.1 hq).1]
    rw [mul_assoc]
    exact (Nat.cast_le.2 h10).trans (by push_cast; exact mul_le_mul_of_nonneg_left (hY μ) (Nat.cast_nonneg _))
end GlobalTheory.Eis.Conv
