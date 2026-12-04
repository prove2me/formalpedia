-- Prove2me | solution 1 for GlobalTheory.PeriodBorel.loc_borel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:08.11948+00:00
-- url     : https://prove2.me/submissions/b74adc35-2eb6-4dbf-bad9-1e90e3e731f8

import Mathlib
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryOfSabMap
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_5e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnitGramFrameBorelChange
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BlockTriangularOfMulEqOne
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_df.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesDifferByIsometryAndTriangularOfPeriods
import Theorems.hex_b5.hex_72.Thm_GlobalTheory_PeriodBorel_eq_zero_of_lattice
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b7.hex_0b.Thm_GlobalTheory_FibreFlag_upper_of_blocks
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_f8.hex_7d.Thm_GlobalTheory_FramePeriod_locPer_apply
import Theorems.hex_62.hex_0f.Thm_GlobalTheory_FramePeriod_loc_compare
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_b0.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_smul_right
import Theorems.hex_93.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_FD_GramDeterminantReal_hermC_smul_right
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_29.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_smul_right
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelCusp
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.PeriodBorel
open GlobalTheory.FramePeriod
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.PeriodBorel
theorem _root_.solution (X : Data E r) (τ : E →+* ℂ) (M M' : Matrix (Fin r) (Fin r) ℂ) (hM : M.det ≠ 0)
    (hM' : M'.det ≠ 0) (A A' : ℕ → ℕ → ℂ) (hA : ∀ i j, j < i → A i j = 0) (hA' : ∀ i j, j < i → A' i j = 0)
    (h1 : ∀ i < r - X.p0, ∀ v ∈ X.Λ, natPer τ X.Gm X.p0 M' (Data.emb τ v) (X.p0 + i) =
      ∑ j ∈ Finset.range (r - X.p0), A i j * natPer τ X.Gm X.p0 M (Data.emb τ v) (X.p0 + j))
    (h2 : ∀ i < X.p0, ∀ v ∈ X.Λ, natPer τ X.Gm X.p0 M' (Data.emb τ v) (X.p0 - 1 - i) =
      ∑ j ∈ Finset.range X.p0, A' i j * natPer τ X.Gm X.p0 M (Data.emb τ v) (X.p0 - 1 - j)) :
    (∀ a c : Fin r, c < a → (M⁻¹ * M') a c = 0) ∧
      ((∀ a, ‖(M⁻¹ * M') a a‖ = 1) → (∀ i < r - X.p0, ‖A i i‖ = 1) ∧ ∀ i < X.p0, ‖A' i i‖ = 1) := by
  classical
  have hq := X.p0_le
  set q := X.p0 with hqd
  let K0 : ℕ → ℕ → ℂ := fun a c =>
    if a < q then (if c < q then A' (q - 1 - a) (q - 1 - c) else 0) else (if c < q then 0 else A (a - q) (c - q))
  let K : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a c => K0 a c
  have hK0 : ∀ a c : Fin r, ¬ ((a : ℕ) < q ↔ (c : ℕ) < q) → K a c = 0 := by
    intro a c hac
    simp only [K, K0, Matrix.of_apply]
    split_ifs <;> tauto
  have hlat : ∀ v ∈ X.Λ, ∀ a, locPer τ X.Gm q M' (Data.emb τ v) a =
      (K *ᵥ locPer τ X.Gm q M (Data.emb τ v)) a := by
    intro v hv a
    have e1 : (K *ᵥ locPer τ X.Gm q M (Data.emb τ v)) a =
        ∑ n ∈ Finset.range (q + (r - q)), K0 a n * natPer τ X.Gm q M (Data.emb τ v) n := by
      rw [Nat.add_sub_cancel' hq, ← Fin.sum_univ_eq_sum_range (fun n => K0 a n * natPer τ X.Gm q M (Data.emb τ v) n)]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [natPer, K]
    have e2 : locPer τ X.Gm q M' (Data.emb τ v) a = natPer τ X.Gm q M' (Data.emb τ v) a := by simp [natPer]
    rw [e1, e2, Finset.sum_range_add]
    by_cases ha : (a : ℕ) < q
    · have := h2 (q - 1 - a) (by omega) v hv
      rw [show q - 1 - (q - 1 - a) = a by omega] at this
      have z0 : ∑ j ∈ Finset.range (r - q), K0 a (q + j) * natPer τ X.Gm q M (Data.emb τ v) (q + j) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [K0, ha]
      rw [this, ← Finset.sum_range_reflect, z0, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show q - 1 - (q - 1 - j) = j by omega]
      simp [K0, ha, hj]
    · have := h1 (a - q) (by omega) v hv
      rw [show q + (a - q) = a by omega] at this
      have z0 : ∑ j ∈ Finset.range q, K0 a j * natPer τ X.Gm q M (Data.emb τ v) j = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [K0, ha, Finset.mem_range.1 hj]
      rw [this, z0, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [K0, ha]
  have hall : ∀ u, locPer τ X.Gm q M' u = K *ᵥ locPer τ X.Gm q M u := by
    intro u
    funext a
    rw [← sub_eq_zero]
    refine eq_zero_of_lattice X τ (fun u => locPer τ X.Gm q M' u a - (K *ᵥ locPer τ X.Gm q M u) a)
      (fun c => if (a : ℕ) < q then conj c else c) (fun u w => ?_) (fun c u => ?_)
      (fun v hv => sub_eq_zero.2 (hlat v hv a)) u
    · simp only [map_add, Matrix.mulVec_add, Pi.add_apply]; ring
    · have hs : ∀ (N : Matrix (Fin r) (Fin r) ℂ) (e : Fin r), locPer τ X.Gm q N (c • u) e =
          (if (e : ℕ) < q then conj c else c) * locPer τ X.Gm q N u e := by
        intro N e
        rw [locPer_apply, locPer_apply]
        split_ifs
        · rw [FD.hermC_smul_right]
        · rw [Matrix.mulVec_smul]; rfl
      simp only [mul_sub, hs, Matrix.mulVec, dotProduct, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hae : ((a : ℕ) < q ↔ (e : ℕ) < q)
      · simp only [hae]; ring
      · rw [hK0 a e hae]; simp
  obtain ⟨c1, c2⟩ := loc_compare τ X.Gm X.Gm_det q M M' K hM hM' hK0 hall
  set B := M⁻¹ * M' with hB
  have hBd : B.det ≠ 0 := by
    rw [hB, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero hM) hM'
  have hup : ∀ a c : Fin r, c < a → B a c = 0 := by
    refine GlobalTheory.FibreFlag.upper_of_blocks q B hBd (fun a c hc hca => ?_) (fun a c hc hca => ?_)
    · rw [← c1 c a hc]
      rw [Fin.lt_def] at hca
      simp only [K, K0, Matrix.of_apply, if_pos hc]
      split_ifs
      · exact hA' _ _ (by omega)
      · rfl
    · rw [Fin.lt_def] at hca
      rw [← c2 a c (by omega)]
      simp only [K, K0, Matrix.of_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hA _ _ (by omega)
  refine ⟨hup, fun hd => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · let a : Fin r := ⟨q + i, by omega⟩
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hBd
    have hinv : B⁻¹.BlockTriangular id := by
      have := Matrix.invertibleOfIsUnitDet _ hBu
      exact Matrix.blockTriangular_inv_of_blockTriangular (fun a c h => hup a c h)
    have e1 : B⁻¹ a a * B a a = 1 := by
      have := congrFun (congrFun (Matrix.nonsing_inv_mul B hBu) a) a
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single a] at this
      · exact this
      · intro c _ hc
        rcases lt_or_gt_of_ne hc with h | h
        · rw [hinv h, zero_mul]
        · rw [hup _ _ h, mul_zero]
      · simp
    have e2 := congrArg norm e1
    rw [norm_mul, hd, mul_one, norm_one, ← c2 a a (by simp [a])] at e2
    simpa [K, K0, a] using e2
  · let a : Fin r := ⟨q - 1 - i, by omega⟩
    have ha : (a : ℕ) < q := by simp only [a]; omega
    have e2 := hd a
    rw [← c1 a a ha] at e2
    simp only [K, K0, Matrix.of_apply, if_pos ha] at e2
    rwa [show q - 1 - (a : ℕ) = i by simp only [a]; omega] at e2
end GlobalTheory.PeriodBorel
