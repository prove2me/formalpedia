-- Prove2me | solution 1 for GlobalTheory.FrameStep.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:20:05.110146+00:00
-- url     : https://prove2.me/submissions/3d5c718c-e82f-4baf-a41d-203007f7c36a

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Theorems.hex_d4.hex_97.Thm_GlobalTheory_FrameStep_cT_add
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.FrameStep
open Formalism.UG (cT cT_mul cT_one UJ)
variable {A : Type} [CommRing A] (s : A →+* A) {m n : Type} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]
namespace GlobalTheory.FrameStep
theorem _root_.solution (J : Matrix m m A) (J' : Matrix n n A) (X : Matrix m (Fin 1) A)
    (B : Matrix m n A) (L₁ : Matrix (Fin 1) m A) (L : Matrix n m A) (c : Matrix (Fin 1) (Fin 1) A)
    (hL : L₁ = c * (cT s X * J)) (h11 : L₁ * X = 1) (h21 : L * X = 0) (h22 : L * B = 1)
    (hsum : X * L₁ + B * L = 1) (hXB : cT s X * J * B = 0) (hBX : cT s B * J * X = 0)
    (hBB : cT s B * J * B = J') (S : Subgroup (UJ s J))
    (hS : ∀ g : UJ s J, g ∈ S ↔ ((g : GL m A) : Matrix m m A) * X = X) :
    ∃ e : S ≃* UJ s J', ∀ g : S, (((g : UJ s J) : GL m A) : Matrix m m A) * B =
      B * (((e g : UJ s J') : GL n A) : Matrix n n A) := by
  have h12 : L₁ * B = 0 := by rw [hL, Matrix.mul_assoc, hXB, Matrix.mul_zero]
  let mt : S → Matrix m m A := fun g => (((g : UJ s J) : GL m A) : Matrix m m A)
  have mt_mul : ∀ g h, mt (g * h) = mt g * mt h := fun g h => rfl
  have mt_one : mt 1 = 1 := rfl
  have hU : ∀ g, cT s (mt g) * J * mt g = J := fun g => (g : UJ s J).2
  have hX : ∀ g, mt g * X = X := fun g => (hS _).1 g.2
  have key : ∀ g, mt g * B = B * (L * mt g * B) := by
    intro g
    have h1 : cT s X * J * (mt g * B) = 0 := by
      calc cT s X * J * (mt g * B) = cT s (mt g * X) * J * (mt g * B) := by rw [hX]
        _ = cT s X * (cT s (mt g) * J * mt g) * B := by
          rw [_root_.Formalism.UG.cT_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hU, hXB]
    have h2 : L₁ * (mt g * B) = 0 := by rw [hL, Matrix.mul_assoc, h1, Matrix.mul_zero]
    calc mt g * B = (X * L₁ + B * L) * (mt g * B) := by rw [hsum, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.add_mul, Matrix.mul_assoc X, h2, Matrix.mul_zero, zero_add]
        simp only [Matrix.mul_assoc]
  have φmul : ∀ g h, L * mt (g * h) * B = (L * mt g * B) * (L * mt h * B) := by
    intro g h
    rw [mt_mul, Matrix.mul_assoc L, Matrix.mul_assoc (mt g), key h]
    simp only [Matrix.mul_assoc]
  have φone : L * mt 1 * B = 1 := by rw [mt_one, Matrix.mul_one, h22]
  let φu : S → GL n A := fun g =>
    ⟨L * mt g * B, L * mt g⁻¹ * B, by rw [← φmul, mul_inv_cancel, φone],
      by rw [← φmul, inv_mul_cancel, φone]⟩
  have φmem : ∀ g, φu g ∈ UJ s J' := by
    intro g
    show cT s (L * mt g * B) * J' * (L * mt g * B) = J'
    calc cT s (L * mt g * B) * J' * (L * mt g * B)
        = cT s (B * (L * mt g * B)) * J * (B * (L * mt g * B)) := by
          rw [← hBB, _root_.Formalism.UG.cT_mul s B]; simp only [Matrix.mul_assoc]
      _ = cT s B * (cT s (mt g) * J * mt g) * B := by
          rw [← key, _root_.Formalism.UG.cT_mul]; simp only [Matrix.mul_assoc]
      _ = J' := by rw [hU, hBB]
  let φ : S →* UJ s J' := MonoidHom.mk' (fun g => ⟨φu g, φmem g⟩)
    (fun g h => Subtype.ext (Units.ext (φmul g h)))
  have ψX : ∀ k : Matrix n n A, (X * L₁ + B * k * L) * X = X := by
    intro k
    rw [Matrix.add_mul, Matrix.mul_assoc X, h11, Matrix.mul_assoc _ L, h21]; simp
  have ψB : ∀ k : Matrix n n A, (X * L₁ + B * k * L) * B = B * k := by
    intro k
    rw [Matrix.add_mul, Matrix.mul_assoc X, h12, Matrix.mul_assoc _ L, h22]; simp
  have ψmul : ∀ k k' : Matrix n n A, k * k' = 1 →
      (X * L₁ + B * k * L) * (X * L₁ + B * k' * L) = 1 := by
    intro k k' hk
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ψX, Matrix.mul_assoc B k', ← Matrix.mul_assoc _ B, ψB,
      Matrix.mul_assoc B, ← Matrix.mul_assoc k, hk, Matrix.one_mul, hsum]
  have hinj : Function.Injective φ := by
    intro g h hgh
    have h1 : L * mt g * B = L * mt h * B := congrArg (fun u : UJ s J' => ((u : GL n A) : Matrix n n A)) hgh
    have h2 : mt g * B = mt h * B := by rw [key g, key h, h1]
    have h3 : mt g = mt h := by
      rw [← Matrix.mul_one (mt g), ← Matrix.mul_one (mt h), ← hsum, Matrix.mul_add, Matrix.mul_add]
      simp only [← Matrix.mul_assoc]
      rw [hX, hX, h2]
    exact Subtype.ext (Subtype.ext (Units.ext h3))
  have hsurj : Function.Surjective φ := by
    intro u
    set k : Matrix n n A := ((u : GL n A) : Matrix n n A) with hk
    have hku : cT s k * J' * k = J' := u.2
    let ψ : GL m A := ⟨X * L₁ + B * k * L, X * L₁ + B * (((u : GL n A)⁻¹ : GL n A) : Matrix n n A) * L,
      ψmul _ _ (Units.mul_inv _), ψmul _ _ (Units.inv_mul _)⟩
    have hψ : ψ ∈ UJ s J := by
      show cT s (X * L₁ + B * k * L) * J * (X * L₁ + B * k * L) = J
      have gen : ∀ k₁ : Matrix n n A, cT s (X * L₁ + B * k₁ * L) * J * (X * L₁ + B * k₁ * L) =
          cT s L₁ * (cT s X * J * X) * L₁ + cT s L * (cT s k₁ * J' * k₁) * L := by
        intro k₁
        have : cT s (X * L₁ + B * k₁ * L) * J * (X * L₁ + B * k₁ * L) =
            cT s L₁ * (cT s X * J * X) * L₁ + cT s L₁ * (cT s X * J * B) * k₁ * L +
            (cT s L * cT s k₁ * (cT s B * J * X) * L₁ +
              cT s L * (cT s k₁ * (cT s B * J * B) * k₁) * L) := by
          simp only [cT_add, _root_.Formalism.UG.cT_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
        rw [this, hXB, hBX, hBB]; simp
      have g1 := gen 1
      rw [Matrix.mul_one B, hsum, _root_.Formalism.UG.cT_one, _root_.Formalism.UG.cT_one] at g1
      simp only [Matrix.one_mul, Matrix.mul_one] at g1
      rw [gen, hku, ← g1]
    refine ⟨⟨⟨ψ, hψ⟩, (hS _).2 (ψX k)⟩, Subtype.ext (Units.ext ?_)⟩
    show L * (X * L₁ + B * k * L) * B = k
    rw [Matrix.mul_assoc, ψB, ← Matrix.mul_assoc, h22, Matrix.one_mul]
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun g => key g⟩
end GlobalTheory.FrameStep
