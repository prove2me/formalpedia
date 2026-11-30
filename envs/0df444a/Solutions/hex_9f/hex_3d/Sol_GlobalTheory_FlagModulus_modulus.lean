-- Prove2me | solution 1 for GlobalTheory.FlagModulus.modulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:10:41.186138+00:00
-- url     : https://prove2.me/submissions/0f69595e-1300-42de-8e36-eeb93c2da7cb

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_b1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConjStatement
import Definitions.hex_de.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitaryStatement
import Definitions.hex_5c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankAndDetOfRealBasisSkewPartStatement
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubledFlagSumEqUnipotentDimAndLayerProdStatement
import Definitions.hex_09.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasisReTraceMulConjTransposeStatement
import Definitions.hex_f6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjGaugeMeasureEqInvDetSmulStatement
import Definitions.hex_06.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviConjHaarModulus
import Theorems.hex_19.hex_33.Thm_GlobalTheory_FlagModulus_inG_conj
import Theorems.hex_58.hex_45.Thm_GlobalTheory_FlagModulus_mem_perpJ
import Theorems.hex_27.hex_cc.Thm_GlobalTheory_FlagModulus_dblFlag_succ
import Theorems.hex_c7.hex_04.Thm_GlobalTheory_FlagModulus_dblFlag_castSucc
import Theorems.hex_b8.hex_23.Thm_GlobalTheory_FlagModulus_dblFlag_last
import Theorems.hex_4d.hex_81.Thm_GlobalTheory_FlagModulus_dblFlag_sub
import Theorems.hex_8e.hex_0c.Thm_GlobalTheory_FlagModulus_dblFlag_dual
import Theorems.hex_74.hex_94.Thm_GlobalTheory_FlagModulus_dblFlag_mono
import Theorems.hex_64.hex_58.Thm_GlobalTheory_FlagModulus_dblFlag_zero
import Theorems.hex_8a.hex_93.Thm_GlobalTheory_FlagModulus_dblFlag_top
import Theorems.hex_f2.hex_00.Thm_GlobalTheory_FlagModulus_dblFlag_keeps
import Theorems.hex_5f.hex_ec.Thm_GlobalTheory_FlagModulus_adj_mem_lower
import Theorems.hex_14.hex_8f.Thm_GlobalTheory_FlagModulus_mem_lower_half
import Theorems.hex_7b.hex_93.Thm_GlobalTheory_FlagModulus_conj_mem_lower
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_f8.hex_4f.Thm_GlobalTheory_FlagLeviGroup_form_inv
import Theorems.hex_fe.hex_a1.Thm_GlobalTheory_FlagLeviGroup_levi_compact_subgroups
import Theorems.hex_28.hex_d6.Thm_GlobalTheory_FlagMeas_UnipRad_flagN_subgroup_closed_keeps
import Theorems.hex_d1.hex_d6.Thm_GlobalTheory_GaugeSubLip_lower
import Theorems.hex_80.hex_52.Thm_GlobalTheory_GaugeSubLoc_uMat_mul_inv
import Theorems.hex_f7.hex_63.Thm_GlobalTheory_T_doubledFlag_sum_eq_unipotentDim_and_layerProd
import Theorems.hex_a6.hex_d1.Thm_GlobalTheory_T_finrank_and_det_of_real_basis_skew_part
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_T_flagNilradical_finrank_and_abs_det_conj
import Theorems.hex_38.hex_d4.Thm_GlobalTheory_T_map_conj_gaugeMeasure_eq_inv_det_smul
import Theorems.hex_73.hex_72.Thm_GlobalTheory_T_signedFormOrthogonal_finrank_det_unitary
import Theorems.hex_9d.hex_c6.Thm_P2M_GlobalTheory_T_exists_orthonormal_basis_re_trace_mul_conjTranspose__31971a1d07a7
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
open Formalism.REAL (Jm inG UJ Jm_mul_self Jm_conjTranspose)
variable {n : ℕ} {ε : Fin n → Bool}
variable {a : ℕ}
variable {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.FlagModulus
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), (∀ i, 1 ≤ j i) → IsIsoFlag ε j W → ∀ μ, IsGaugeSub (flagN ε W) (dimN n j) μ → ∀ m ∈ flagM ε W, μ.map (fun u => m * u * m⁻¹) = ENNReal.ofReal (layerProd n 1 j (locSize j W (uMat m)) id) • μ := by
  intro n ε a j W hj hW μ hμ m hm
  obtain ⟨⟨N, hN⟩, hNc, -⟩ := GlobalTheory.FlagMeas.UnipRad.flagN_subgroup_closed_keeps n ε a j W hW
  obtain ⟨⟨M, hM⟩, -, -, -, hconj⟩ := GlobalTheory.FlagLeviGroup.levi_compact_subgroups n ε a W
  have hmk : ∀ i, ∀ y ∈ W i, uMat m *ᵥ y ∈ W i := fun i y hy => (hm i y hy).1
  have hkeep : ∀ s, ∀ y ∈ dblFlag ε W s, uMat m *ᵥ y ∈ dblFlag ε W s := dblFlag_keeps m hmk
  have hmi : m⁻¹ ∈ flagM ε W := by
    rw [← hM]
    exact M.inv_mem (by rw [← SetLike.mem_coe, hM]; exact hm)
  have hS : ∀ g, g ∈ N ↔ m * g * m⁻¹ ∈ N := by
    intro g
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, hN]
    refine ⟨hconj m hm g, fun h => ?_⟩
    have h2 := hconj m⁻¹ hmi _ h
    have e : m⁻¹ * (m * g * m⁻¹) * m⁻¹⁻¹ = g := by group
    rwa [e] at h2
  have hNinv : ∀ g, g ∈ flagN ε W → g⁻¹ ∈ flagN ε W := by
    intro g hg
    rw [← hN] at hg ⊢
    exact N.inv_mem hg
  have half : ∀ g : UJ ε, g ∈ flagN ε W ↔ uMat g - 1 ∈ lower (dblFlag ε W) (a + 1) := by
    intro g
    rw [mem_lower_half]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact Iff.rfl
  have hNA : ∀ g : UJ ε, g ∈ flagN ε W ↔ uMat g - 1 ∈ lower (dblFlag ε W) (2 * a + 1) := by
    intro g
    constructor
    · intro hg
      have h1 : ∀ s, s < a + 1 → ∀ y ∈ dblFlag ε W (s + 1), (uMat g - 1) *ᵥ y ∈ dblFlag ε W s :=
        (half g).1 hg
      have h2 : ∀ s, s < a + 1 → ∀ y ∈ dblFlag ε W (s + 1), (uMat g⁻¹ - 1) *ᵥ y ∈ dblFlag ε W s :=
        (half g⁻¹).1 (hNinv g hg)
      show ∀ s, s < 2 * a + 1 → ∀ y ∈ dblFlag ε W (s + 1), (uMat g - 1) *ᵥ y ∈ dblFlag ε W s
      intro s hs y hy
      by_cases hsa : s < a + 1
      · exact h1 s hsa y hy
      · have e1 : dblFlag ε W s = perpJ ε (dblFlag ε W (2 * a + 1 - s)) := by
          have h := dblFlag_dual (ε := ε) (W := W) (s := 2 * a + 1 - s) (by omega)
          rwa [show 2 * a + 1 - (2 * a + 1 - s) = s by omega] at h
        have e2 : dblFlag ε W (s + 1) = perpJ ε (dblFlag ε W (2 * a - s)) := by
          have h := dblFlag_dual (ε := ε) (W := W) (s := 2 * a - s) (by omega)
          rwa [show 2 * a + 1 - (2 * a - s) = s + 1 by omega] at h
        rw [e1, mem_perpJ]
        rw [e2, mem_perpJ] at hy
        intro x hx
        have h3 := GlobalTheory.FlagLeviGroup.form_inv g⁻¹ x y
        rw [inv_inv] at h3
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, dotProduct_sub, h3, ← sub_dotProduct,
          ← star_sub]
        have e3 : uMat g⁻¹ *ᵥ x - x = (uMat g⁻¹ - 1) *ᵥ x := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        rw [e3]
        exact hy _ (h2 (2 * a - s) (by omega) x (by rwa [show 2 * a - s + 1 = 2 * a + 1 - s by omega]))
    · intro h
      apply (half g).2
      have h' : ∀ s, s < 2 * a + 1 → ∀ y ∈ dblFlag ε W (s + 1), (uMat g - 1) *ᵥ y ∈ dblFlag ε W s := h
      show ∀ s, s < a + 1 → ∀ y ∈ dblFlag ε W (s + 1), (uMat g - 1) *ᵥ y ∈ dblFlag ε W s
      exact fun s hs => h' s (by omega)
  have hAmul : ∀ X ∈ lower (dblFlag ε W) (2 * a + 1), ∀ Y ∈ lower (dblFlag ε W) (2 * a + 1),
      X * Y ∈ lower (dblFlag ε W) (2 * a + 1) := by
    intro X hX Y hY
    have hX' : ∀ s, s < 2 * a + 1 → ∀ y ∈ dblFlag ε W (s + 1), X *ᵥ y ∈ dblFlag ε W s := hX
    have hY' : ∀ s, s < 2 * a + 1 → ∀ y ∈ dblFlag ε W (s + 1), Y *ᵥ y ∈ dblFlag ε W s := hY
    show ∀ s, s < 2 * a + 1 → ∀ y ∈ dblFlag ε W (s + 1), (X * Y) *ᵥ y ∈ dblFlag ε W s
    intro s hs y hy
    rw [← Matrix.mulVec_mulVec]
    rcases s with _ | s
    · have h0 : Y *ᵥ y ∈ dblFlag ε W 0 := hY' 0 hs y hy
      rw [dblFlag_zero hW, Submodule.mem_bot] at h0
      rw [h0, Matrix.mulVec_zero]
      exact zero_mem _
    · exact dblFlag_mono hW (Nat.le_succ s) (hX' s (by omega) _ (hY' (s + 1) hs y hy))
  obtain ⟨d, E, hEo, hEli, hEspan⟩ :=
    GlobalTheory.T.exists_orthonormal_basis_re_trace_mul_conjTranspose' n ((lower (dblFlag ε W) (2 * a + 1)).restrictScalars ℝ ⊓ lieSub ε)
  have hE : ∀ X, (X ∈ lower (dblFlag ε W) (2 * a + 1) ∧ inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E) := by
    intro X
    rw [← hEspan]
    exact Iff.rfl
  have h55 := GlobalTheory.T.finrank_and_det_of_real_basis_skew_part n ε (lower (dblFlag ε W) (2 * a + 1)) d E (fun X hX => adj_mem_lower hX) hEli hE
  have hdet1 : ‖(uMat m).det‖ = 1 :=
    ((GlobalTheory.T.signedFormOrthogonal_finrank_det_unitary n ε ⊥ (perpJ ε ⊥) (fun y => mem_perpJ)).2.2 m).1
  have h38 := GlobalTheory.T.flagNilradical_finrank_and_abs_det_conj n (uMat m) (uMat m⁻¹) (2 * a + 1) (dblFlag ε W) (lower (dblFlag ε W) (2 * a + 1))
    (GlobalTheory.FlagLeviGroup.uMat_mul_inv m) hdet1 (dblFlag_mono hW) (dblFlag_zero hW) (dblFlag_top hW) hkeep
    (fun X => Iff.rfl)
  have hDpos : ∀ s, 0 < detOn (uMat m) (dblFlag ε W s) := fun s =>
    (((GlobalTheory.T.signedFormOrthogonal_finrank_det_unitary n ε (dblFlag ε W s) (perpJ ε (dblFlag ε W s)) (fun y => mem_perpJ)).2.2 m).2 (hkeep s)).2.2
  have hD0 : detOn (uMat m) (dblFlag ε W 0) = 1 := by
    rw [dblFlag_zero hW]
    have hb : ∀ y ∈ (⊥ : Submodule ℂ (Fin n → ℂ)), Matrix.toLin' (uMat m) y ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := by
      intro y hy
      rw [(Submodule.mem_bot ℂ).1 hy, map_zero]
      exact zero_mem _
    unfold detOn
    rw [dif_pos hb, LinearMap.det_eq_one_of_subsingleton, norm_one]
  have hν0 : Module.finrank ℂ (dblFlag ε W 0) = 0 := by rw [dblFlag_zero hW, finrank_bot]
  have hνs : ∀ i : Fin a, Module.finrank ℂ (dblFlag ε W (i + 1)) = Module.finrank ℂ (dblFlag ε W i) + j i := by
    intro i
    rw [dblFlag_succ, dblFlag_castSucc]
    exact hW.2.2.1 i
  have h2ν : 2 * Module.finrank ℂ (dblFlag ε W a) ≤ n := by
    have h40 := (GlobalTheory.T.signedFormOrthogonal_finrank_det_unitary n ε (dblFlag ε W a) (perpJ ε (dblFlag ε W a)) (fun y => mem_perpJ)).1
    have hle : dblFlag ε W a ≤ perpJ ε (dblFlag ε W a) := by
      rw [dblFlag_last]
      intro x hx
      rw [mem_perpJ]
      intro x' hx'
      exact hW.2.2.2 x' hx' x hx
    have h3 := Submodule.finrank_mono hle
    omega
  have hsym : ∀ s, s ≤ a → detOn (uMat m) (dblFlag ε W (2 * a + 1 - s)) = detOn (uMat m) (dblFlag ε W s) ∧
      Module.finrank ℂ (dblFlag ε W (2 * a + 1 - s)) + Module.finrank ℂ (dblFlag ε W s) = n := by
    intro s hs
    have h40 := GlobalTheory.T.signedFormOrthogonal_finrank_det_unitary n ε (dblFlag ε W s) (perpJ ε (dblFlag ε W s)) (fun y => mem_perpJ)
    rw [dblFlag_sub hs]
    exact ⟨((h40.2.2 m).2 (hkeep s)).2.1, h40.1⟩
  have h56 := GlobalTheory.T.doubledFlag_sum_eq_unipotentDim_and_layerProd n a j (fun s => detOn (uMat m) (dblFlag ε W s))
    (fun s => Module.finrank ℂ (dblFlag ε W s)) hj hDpos hD0 hν0 hνs h2ν hsym
  have hconjE : ∀ k, uMat m * E k * uMat m⁻¹ ∈ Submodule.span ℝ (Set.range E) := by
    intro k
    have hk := (hE (E k)).2 (Submodule.subset_span ⟨k, rfl⟩)
    exact (hE _).1 ⟨conj_mem_lower m hkeep hk.1, inG_conj m hk.2⟩
  choose z hz using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hconjE k)
  let L : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => z k i
  have hL : ∀ k, uMat m * E k * uMat m⁻¹ = ∑ i, L i k • E i := fun k => (hz k).symm
  let φ : lower (dblFlag ε W) (2 * a + 1) →ₗ[ℂ] lower (dblFlag ε W) (2 * a + 1) :=
    { toFun := fun X => ⟨uMat m * X * uMat m⁻¹, conj_mem_lower m hkeep X.2⟩
      map_add' := fun X Y => by
        ext1
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by
        ext1
        simp }
  have hφ : ∀ X : lower (dblFlag ε W) (2 * a + 1),
      ((φ X : lower (dblFlag ε W) (2 * a + 1)) : Matrix (Fin n) (Fin n) ℂ) = uMat m * X * uMat m⁻¹ :=
    fun X => rfl
  have hdetφ : LinearMap.det φ = ((L.det : ℝ) : ℂ) := h55.2 φ L (fun k _ => hL k)
  have hnorm := h38.2 φ hφ
  have habs : |L.det| = ∏ s ∈ Finset.range (2 * a + 1), detOn (uMat m) (dblFlag ε W s) ^
      Module.finrank ℂ (dblFlag ε W (s + 1)) / detOn (uMat m) (dblFlag ε W (s + 1)) ^
      Module.finrank ℂ (dblFlag ε W s) := by
    rw [← hnorm, hdetφ, Complex.norm_real, Real.norm_eq_abs]
  have hP : 0 < ∏ s ∈ Finset.range (2 * a + 1), detOn (uMat m) (dblFlag ε W s) ^
      Module.finrank ℂ (dblFlag ε W (s + 1)) / detOn (uMat m) (dblFlag ε W (s + 1)) ^
      Module.finrank ℂ (dblFlag ε W s) :=
    Finset.prod_pos fun s _ => div_pos (pow_pos (hDpos s) _) (pow_pos (hDpos (s + 1)) _)
  have hLne : L.det ≠ 0 := abs_pos.1 (by rw [habs]; exact hP)
  have hd : d = dimN n j := by
    rw [← h55.1, h38.1]
    exact h56.1
  have hNA' : ∀ g, g ∈ N ↔ uMat g - 1 ∈ (lower (dblFlag ε W) (2 * a + 1)).restrictScalars ℝ := by
    intro g
    rw [← SetLike.mem_coe, hN]
    exact hNA g
  have h28 := GlobalTheory.T.map_conj_gaugeMeasure_eq_inv_det_smul n ε ((lower (dblFlag ε W) (2 * a + 1)).restrictScalars ℝ) d E N hAmul hEo hE hNA'
    (by rw [hN]; exact hNc) μ (by rw [hN, hd]; exact hμ) m L hS hL hLne
  have hloc : locSize j W (uMat m) = fun i : Fin a =>
      (detOn (uMat m) (dblFlag ε W (i + 1)) / detOn (uMat m) (dblFlag ε W i)) ^ (-(1 : ℝ) / j i) := by
    funext i
    rw [dblFlag_succ, dblFlag_castSucc]
    rfl
  have hfin : layerProd n 1 j (locSize j W (uMat m)) id = |L.det|⁻¹ := by
    rw [hloc, habs]
    exact h56.2
  rw [h28, hfin]
end GlobalTheory.FlagModulus
