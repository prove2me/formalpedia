-- Prove2me | solution 1 for GlobalTheory.LevNorm.normaliser_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:48:42.140241+00:00
-- url     : https://prove2.me/submissions/1cb44139-adae-4168-8db8-e007de6f983e

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPatternStatement
import Definitions.hex_a4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevelStatement
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfConjIntegralGeneratorsStatement
import Definitions.hex_9f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinRangeGLEqTopMatrixStatement
import Definitions.hex_50.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdjoinUnitaryGroupHermitianLocalEqTopStatement
import Definitions.hex_9e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryScalarMulIntegralLocalToGlobalStatement
import Definitions.hex_6d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryIntegralOfSplitPlaceComponentStatement
import Definitions.hex_b1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOneWithResiduesAtSplitPlacesStatement
import Definitions.hex_af.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserCore
import Theorems.hex_43.hex_c6.Thm_GlobalTheory_LevNorm_bc_injective
import Theorems.hex_59.hex_c9.Thm_GlobalTheory_LevNorm_bc_surjective
import Theorems.hex_bb.hex_30.Thm_GlobalTheory_LevNorm_bc_pO
import Theorems.hex_de.hex_0e.Thm_GlobalTheory_LevNorm_bc_res
import Theorems.hex_5c.hex_c7.Thm_GlobalTheory_LevNorm_loc_split
import Theorems.hex_84.hex_64.Thm_GlobalTheory_LevNorm_loc_inert
import Theorems.hex_a0.hex_40.Thm_GlobalTheory_LevNorm_conj_of_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_LevNorm_PlaceSys_exists_bar
import Theorems.hex_a7.hex_57.Thm_GlobalTheory_LevNorm_PlaceSys_exists_res
import Theorems.hex_6b.hex_23.Thm_GlobalTheory_T_adjoin_range_GL_eq_top_matrix
import Theorems.hex_81.hex_a1.Thm_GlobalTheory_T_exists_normOne_with_residues_at_splitPlaces
import Theorems.hex_16.hex_6d.Thm_GlobalTheory_T_isScalarMulIntegral_of_conj_integral_generators
import Theorems.hex_62.hex_c8.Thm_GlobalTheory_T_isScalarMul_integral_of_normalizes_symmetricLevel
import Theorems.hex_a8.hex_c9.Thm_GlobalTheory_T_normaliser_unipSym_char_pattern
import Theorems.hex_88.hex_28.Thm_GlobalTheory_T_unitary_scalarMulIntegral_local_to_global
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
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] (r : ∀ Q, S →+* k Q)
  (σ : A →+* A) {n : ℕ} (ρ κ : ℕ) (G : GL (Fin n) S) (T : Finset P) (ψ : ∀ Q, AddChar (k Q) ℂ) (a : ∀ Q, Fin n → Fin n → k Q)
variable {r σ ρ κ G T ψ a} (Z : PlaceSys A S P k r)
namespace GlobalTheory.LevNorm
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hS : ∀ a ∈ S, σ a ∈ S) (hn : n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (hκ : 2 ≤ κ)
    (hG : cT σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))
    (hT : ∀ Q ∈ T, ∀ Q' ∈ T, σ (Z.e Q) ≠ Z.e Q')
    (hun : ∀ Q, σ (Z.e Q) = Z.e Q → ∃ δ : S, r Q (δ - ⟨σ δ, hS _ δ.2⟩) ≠ 0)
    (hψ : ∀ Q ∈ T, ψ Q ≠ 1) (ha : ∀ Q ∈ T, ∀ i j, symEdge ρ κ i j → a Q i j ≠ 0)
    {m : GL (Fin n) A} (hU : m ∈ UJ σ ((bc S.subtype G : GL (Fin n) A) : Matrix (Fin n) (Fin n) A))
    (hm : Keeps r σ ρ κ G T ψ a m) (hm' : Keeps r σ ρ κ G T ψ a m⁻¹) :
    ∃ (z : A) (c : S) (x : GL (Fin n) S), z * σ z = 1 ∧ (c : A) * σ c = 1 ∧
      (∀ b : A, (∀ Q ∈ T, Z.p Q b ∈ Z.O Q ∧ Z.p Q (σ b) ∈ Z.O Q) → (1 - (c : A)) * b ∈ S) ∧
      (m : Matrix (Fin n) (Fin n) A) = z • ((bc S.subtype x : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) ∧
      ∀ Q ∈ T, ∃ h ∈ unipSym (k Q) n ρ κ,
        ((bc (r Q) x : GL (Fin n) (k Q)) : Matrix (Fin n) (Fin n) (k Q)) = midDiag n ρ κ 1 (r Q c) * (h : Matrix (Fin n) (Fin n) (k Q)) := by
  classical
  choose bar hbar using Z.exists_bar hσ
  choose f hf0 hf using Z.exists_res
  have hb1 : ∀ Q ∈ T, Q ≠ bar Q := fun Q hQ e => hT Q hQ Q hQ (by rw [hbar, ← e])
  have hb2 : ∀ Q ∈ T, bar Q ∉ T := fun Q hQ e => hT Q hQ _ e (hbar Q)
  have hscT : ∀ Q ∈ T, IsScal (Z.O Q) (bc (Z.p Q) m) := fun Q hQ =>
    GlobalTheory.T.isScalarMul_integral_of_normalizes_symmetricLevel _ _ _ (f Q) (hf0 Q) n ρ κ hn hρ (ψ Q) (hψ Q hQ) (a Q) (ha Q hQ) _
      (fun y hy => by
        obtain ⟨y', h1, h2⟩ := loc_split Z hσ hS hG (hbar Q) (hb1 Q hQ) (hb2 Q hQ) (hf Q) hm y fun _ => hy
        exact ⟨y', h1, (h2 hQ).2⟩)
      (fun y hy => by
        obtain ⟨y', h1, -⟩ := loc_split Z hσ hS hG (hbar Q) (hb1 Q hQ) (hb2 Q hQ) (hf Q) hm' y fun _ => hy
        exact ⟨y', by rwa [map_inv, inv_inv] at h1⟩)
  obtain ⟨z₁, x₁, hz₁, hx₁⟩ := GlobalTheory.T.unitary_scalarMulIntegral_local_to_global Z σ hσ hS n G m hU fun Q => by
    by_cases hQ : Q ∈ T
    · exact Or.inl (hscT Q hQ)
    by_cases hQ' : bar Q ∈ T
    · exact Or.inr ⟨bar Q, by rw [← hbar, hσ], hscT _ hQ'⟩
    left
    by_cases e : Q = bar Q
    · have h1 : σ (Z.e Q) = Z.e Q := by rw [hbar, ← e]
      obtain ⟨δ, hδ⟩ := hun Q h1
      exact loc_inert Z hσ hS (by omega) hG h1 hQ δ hδ hm
    · refine GlobalTheory.T.isScalarMulIntegral_of_conj_integral_generators _ _ n _ _ (GlobalTheory.T.adjoin_range_GL_eq_top_matrix _ n) fun y _ => ?_
      obtain ⟨y', h1, -⟩ := loc_split Z hσ hS hG (hbar Q) e hQ' (hf Q) hm y fun h => absurd h hQ
      exact ⟨y', h1⟩
  have red : ∀ x : GL (Fin n) S, Keeps r σ ρ κ G T ψ a (bc S.subtype x) → ∀ Q ∈ T, ∀ h ∈ unipSym (k Q) n ρ κ,
      bc (r Q) x * h * (bc (r Q) x)⁻¹ ∈ unipSym (k Q) n ρ κ ∧
        ψ Q (edgeVal ρ κ (a Q) (bc (r Q) x * h * (bc (r Q) x)⁻¹)) = ψ Q (edgeVal ρ κ (a Q) h) := by
    intro x hx Q hQ h hh
    obtain ⟨y, rfl⟩ := bc_surjective (hf0 Q) h
    obtain ⟨y', h1, h2⟩ := loc_split Z hσ hS hG (hbar Q) (hb1 Q hQ) (hb2 Q hQ) (hf Q) hx y fun _ => hh
    have h3 : y' = bc (Z.pO Q) x * y * (bc (Z.pO Q) x)⁻¹ :=
      bc_injective (Z.O Q).subtype_injective (by rw [h1, map_mul, map_mul, map_inv, bc_pO])
    have h4 := h2 hQ
    rwa [h3, map_mul, map_mul, map_inv, bc_res Z (hf Q)] at h4
  have k1 : Keeps r σ ρ κ G T ψ a (bc S.subtype x₁) := fun x hx => by
    obtain ⟨x', h1, h2⟩ := hm x hx
    exact ⟨x', by rw [h1, (conj_of_smul hz₁ hx₁ _).1], h2⟩
  have k2 : Keeps r σ ρ κ G T ψ a (bc S.subtype x₁⁻¹) := fun x hx => by
    obtain ⟨x', h1, h2⟩ := hm' x hx
    exact ⟨x', by rw [h1, map_inv, inv_inv, inv_inv, (conj_of_smul hz₁ hx₁ _).2], h2⟩
  have fin : ∀ Q, ∃ s c : (k Q)ˣ, Q ∈ T → ∃ h ∈ unipSym (k Q) n ρ κ,
      ((bc (r Q) x₁ : GL (Fin n) (k Q)) : Matrix (Fin n) (Fin n) (k Q)) =
        midDiag n ρ κ (s : k Q) (c : k Q) * (h : Matrix (Fin n) (Fin n) (k Q)) := fun Q => by
    by_cases hQ : Q ∈ T
    · obtain ⟨s, c, h⟩ := GlobalTheory.T.normaliser_unipSym_char_pattern (k Q) n ρ κ hn hρ hκ (ψ Q) (hψ Q hQ) (a Q) (ha Q hQ) _ (red x₁ k1 Q hQ) fun h hh => by
        have := (red _ k2 Q hQ h hh).1
        rwa [map_inv, inv_inv] at this
      exact ⟨s, c, fun _ => h⟩
    · exact ⟨1, 1, fun h => absurd h hQ⟩
  choose s c hsc using fin
  obtain ⟨z₂, hz₂, hr₂, -⟩ := GlobalTheory.T.exists_normOne_with_residues_at_splitPlaces Z σ hσ hS T hT s
  obtain ⟨c', hc', hrc, hsup⟩ := GlobalTheory.T.exists_normOne_with_residues_at_splitPlaces Z σ hσ hS T hT fun Q => (s Q)⁻¹ * c Q
  let w : S := ⟨σ z₂, hS _ z₂.2⟩
  have hw : z₂ * w = 1 := Subtype.ext hz₂
  have hw' : w * z₂ = 1 := by rw [mul_comm, hw]
  refine ⟨z₁ * z₂, c', ⟨w • x₁.1, z₂ • (x₁⁻¹).1, ?_, ?_⟩, ?_, hc', hsup, ?_, fun Q hQ => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw', Units.mul_inv, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw, Units.inv_mul, one_smul]
  · rw [map_mul, mul_mul_mul_comm, hz₁, hz₂, one_mul]
  · rw [hx₁]
    ext i j
    show z₁ * _ = z₁ * z₂ * (σ z₂ * (x₁.1 i j : A))
    rw [mul_assoc, ← mul_assoc (z₂ : A), hz₂, one_mul]
    rfl
  · obtain ⟨h, hh, e⟩ := hsc Q hQ
    refine ⟨h, hh, ?_⟩
    have h1 : r Q w = ((s Q)⁻¹ : (k Q)ˣ) := by
      have := congrArg (r Q) hw
      rw [map_mul, map_one, hr₂ Q hQ] at this
      exact (Units.inv_eq_of_mul_eq_one_right this).symm
    ext i j
    have e' := congrFun (congrFun e i) j
    show r Q (w * x₁.1 i j) = _
    rw [map_mul, show r Q (x₁.1 i j) = _ from e', h1, hrc Q hQ]
    simp only [midDiag, Matrix.diagonal_mul]
    split_ifs
    · rw [Units.val_mul, mul_assoc]
    · rw [← mul_assoc, Units.inv_mul]
end GlobalTheory.LevNorm
