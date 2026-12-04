-- Prove2me | solution 1 for GlobalTheory.CoverTrace.trace_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:53.337778+00:00
-- url     : https://prove2.me/submissions/2f403497-4a5a-437e-bcdd-2ffa2cf5b256

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_f1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TracePowEqAlongLatticeTowerCover
import Theorems.hex_90.hex_26.Thm_GlobalTheory_CoverTrace_core
import Theorems.hex_6c.hex_f7.Thm_GlobalTheory_CoverTrace_eq_zero_of_le_pow
import Theorems.hex_29.hex_08.Thm_GlobalTheory_CoverTrace_norm_zC
import Theorems.hex_b7.hex_4b.Thm_GlobalTheory_CoverTrace_norm_zC_le_of_dvd
import Theorems.hex_34.hex_45.Thm_GlobalTheory_CoverTrace_norm_gal_C
import Theorems.hex_d0.hex_61.Thm_GlobalTheory_CoverTrace_gal_zOm
import Theorems.hex_75.hex_0d.Thm_GlobalTheory_CoverTrace_trace_sum_smul_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_UnramValue_norm_le_one
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CoverTrace
namespace GlobalTheory.CoverTrace
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] (L₀ : FinExt l) (a : ℕ), 1 ≤ a → ∀ (r : Γ →* GL (Fin a) (Om l)) (Cl : Set (Γ →* GL (Fin a) (Om l))) (Cv : Cover L₀ r Cl) (σ : GQ l) (U : Matrix (Fin Cv.d) (Fin Cv.d) (ℂ_[l])) (U' : ∀ m, Matrix (Fin (Cv.tw.d' m)) (Fin (Cv.tw.d' m)) (ℂ_[l])) (Bd : ℝ) (S : ℕ → ℂ_[l]), S 0 = a → (∀ i j, ‖U i j‖ ≤ Bd) → (∀ m i j, ‖U' m i j‖ ≤ Bd) → (∀ n, ∃ m, n ≤ m ∧ ∀ i j, ‖(U * (Cv.tw.Pi m).map (fun x => algebraMap (Om l) ℂ_[l] (zOm l x)) - (Cv.tw.Pi m).map (fun x => algebraMap (Om l) ℂ_[l] (zOm l x)) * U' m) i j‖ ≤ Bd * ((l : ℝ) ^ n)⁻¹) → (∀ m k n, (∑ i, ((U' m ^ n) *ᵥ fun s => algebraMap (Om l) ℂ_[l] (zOm l ((Cv.lay m).e s))) i • ((Cv.lay m).b i k).map fun x => algebraMap (Om l) ℂ_[l] (σ x)).trace = S n) → ∀ n, (∑ i, ((U ^ n) *ᵥ fun s => algebraMap (Om l) ℂ_[l] (zOm l (Cv.e s))) i • (Cv.b i).map fun x => algebraMap (Om l) ℂ_[l] (σ x)).trace = S n := by
  intro l _ Γ _ _ L₀ a ha r Cl Cv σ U U' Bd S hS0 hU hU' hcomm htr
  let f : Om l →+* ℂ_[l] := (algebraMap (Om l) ℂ_[l]).comp (σ : Om l →+* Om l)
  let Z : ℤ_[l] →+* ℂ_[l] := (algebraMap (Om l) ℂ_[l]).comp (zOm l)
  have hfZ : ∀ x, f (zOm l x) = Z x := fun x => by
    show algebraMap (Om l) ℂ_[l] (σ (zOm l x)) = _
    rw [gal_zOm]; rfl
  have hfn : ∀ x, ‖f x‖ = ‖x‖ := norm_gal_C σ
  let t : Fin Cv.d → ℂ_[l] := fun i => f (Cv.b i).trace
  let v : Fin Cv.d → ℂ_[l] := fun s => Z (Cv.e s)
  have key' : ∀ m k n, (U' m ^ n *ᵥ (fun s => Z ((Cv.lay m).e s))) ⬝ᵥ (fun s => f ((Cv.lay m).b s k).trace) = S n :=
    fun m k n => by rw [← htr m k n]; exact (trace_sum_smul_map _ _ f).symm
  intro n
  rw [show (∑ i, ((U ^ n) *ᵥ fun s => algebraMap (Om l) ℂ_[l] (zOm l (Cv.e s))) i •
      (Cv.b i).map fun x => algebraMap (Om l) ℂ_[l] (σ x)).trace = (U ^ n *ᵥ v) ⬝ᵥ t from trace_sum_smul_map _ _ f]
  have hX0 : (U ^ 0 *ᵥ v) ⬝ᵥ t = a := by
    rw [pow_zero, Matrix.one_mulVec]
    have h1 := congrArg (fun M => f M.trace) Cv.reads.one
    simp only [Matrix.trace_sum, Matrix.trace_smul, map_sum, smul_eq_mul, map_mul, hfZ, Matrix.trace_one,
      Fintype.card_fin, map_natCast] at h1
    simpa [dotProduct, v, t] using h1
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hl0 : (0 : ℝ) < l := by linarith
  set B : ℝ := max Bd 1 with hBdef
  have hB : 1 ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := by linarith
  set τ : ℝ := ∑ i, ‖t i‖ with hτdef
  have hτ : 0 ≤ τ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have ht : ∀ i, ‖t i‖ ≤ τ := fun i => Finset.single_le_sum (fun j _ => norm_nonneg (t j)) (Finset.mem_univ i)
  have est : ∀ N : ℕ, ∃ C : ℂ_[l], ∀ n, ‖(U ^ n *ᵥ v) ⬝ᵥ t - C * S n‖ ≤
      (B ^ n * τ + B ^ n * B * τ + B ^ n) * ((l : ℝ) ^ N)⁻¹ := by
    intro N
    obtain ⟨m, hmN, hm⟩ := hcomm N
    have hεN : 0 ≤ ((l : ℝ) ^ N)⁻¹ := inv_nonneg.2 (pow_nonneg hl0.le N)
    have hε : ((l : ℝ) ^ m)⁻¹ ≤ ((l : ℝ) ^ N)⁻¹ := inv_anti₀ (pow_pos hl0 N) (pow_le_pow_right₀ hl1.le hmN)
    let P : Matrix (Fin Cv.d) (Fin (Cv.tw.d' m)) ℂ_[l] := (Cv.tw.Pi m).map Z
    let v' : Fin (Cv.tw.d' m) → ℂ_[l] := fun s => Z ((Cv.lay m).e s)
    let t' : Fin (Cv.lay m).m → Fin (Cv.tw.d' m) → ℂ_[l] := fun k s => f ((Cv.lay m).b s k).trace
    let T' : Fin (Cv.tw.d' m) → ℂ_[l] := ∑ k, f ((Cv.lay m).c k) • t' k
    refine ⟨∑ k, f ((Cv.lay m).c k), fun n => ?_⟩
    have hT'n : (U' m ^ n *ᵥ v') ⬝ᵥ T' = (∑ k, f ((Cv.lay m).c k)) * S n := by
      simp only [T', dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [key' m k n]
    rw [← hT'n]
    have hv' : ∀ s, ‖v' s‖ ≤ 1 := fun s => (norm_zC _).trans_le (PadicInt.norm_le_one _)
    have hv : ∀ i, ‖(v - P *ᵥ v') i‖ ≤ ((l : ℝ) ^ N)⁻¹ := by
      intro i
      have e : (P *ᵥ v') i = Z ((Cv.tw.Pi m *ᵥ (Cv.lay m).e) i) := by
        simp [P, v', Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [Pi.sub_apply, e, norm_sub_rev, ← map_sub]
      have hd := Cv.unit m i
      rw [Pi.sub_apply] at hd
      exact (norm_zC_le_of_dvd hd).trans hε
    have hc : ∀ i j, ‖(U * P - P * U' m) i j‖ ≤ B * ((l : ℝ) ^ N)⁻¹ := fun i j =>
      (hm i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hεN)
    have hT : ∀ s, ‖(t ᵥ* P - T') s‖ ≤ ((l : ℝ) ^ N)⁻¹ := by
      intro s
      have h := Cv.trace m s
      have e : (t ᵥ* P - T') s = f ((∑ i, zOm l (Cv.tw.Pi m i s) • Cv.b i).trace -
          ∑ k, (Cv.lay m).c k * ((Cv.lay m).b s k).trace) := by
        rw [map_sub, Matrix.trace_sum, map_sum, map_sum]
        simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, T', t', t, P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.trace_smul, map_mul, hfZ, Matrix.map_apply]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e, hfn]
      exact h.trans hε
    have hc' := core U (U' m) P t v v' T' B τ (((l : ℝ) ^ N)⁻¹) (B * ((l : ℝ) ^ N)⁻¹) hB hτ hεN
      (mul_nonneg hB0 hεN) (fun i j => (hU i j).trans (le_max_left _ _))
      (fun i j => (hU' m i j).trans (le_max_left _ _)) ht hv' hv hc hT n
    calc _ ≤ _ := hc'
      _ = _ := by ring
  have ha0 : (a : ℂ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hapos : 0 < ‖(a : ℂ_[l])‖ := norm_pos_iff.2 ha0
  have hKn : 0 ≤ B ^ n * τ + B ^ n * B * τ + B ^ n := by
    have := pow_nonneg hB0 n
    have h2 := mul_nonneg this hτ
    have h3 := mul_nonneg (mul_nonneg this hB0) hτ
    linarith
  have hK0 : 0 ≤ B ^ 0 * τ + B ^ 0 * B * τ + B ^ 0 := by
    have h3 := mul_nonneg hB0 hτ
    simp only [pow_zero, one_mul]
    linarith
  have hbound : ∀ N : ℕ, ‖(U ^ n *ᵥ v) ⬝ᵥ t - S n‖ ≤
      ((B ^ n * τ + B ^ n * B * τ + B ^ n) + (B ^ 0 * τ + B ^ 0 * B * τ + B ^ 0) * ‖S n‖ / ‖(a : ℂ_[l])‖) *
        ((l : ℝ)⁻¹) ^ N := by
    intro N
    obtain ⟨C, hC⟩ := est N
    have h0 := hC 0
    rw [hX0, hS0] at h0
    have hC1 : ‖C - 1‖ * ‖(a : ℂ_[l])‖ ≤ (B ^ 0 * τ + B ^ 0 * B * τ + B ^ 0) * ((l : ℝ) ^ N)⁻¹ := by
      rw [← norm_mul, show (C - 1) * (a : ℂ_[l]) = -((a : ℂ_[l]) - C * a) by ring, norm_neg]
      exact h0
    have hCb : ‖C - 1‖ ≤ (B ^ 0 * τ + B ^ 0 * B * τ + B ^ 0) * ((l : ℝ) ^ N)⁻¹ / ‖(a : ℂ_[l])‖ := by
      rw [le_div_iff₀ hapos]; exact hC1
    rw [show (U ^ n *ᵥ v) ⬝ᵥ t - S n = ((U ^ n *ᵥ v) ⬝ᵥ t - C * S n) + (C - 1) * S n by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc _ ≤ (B ^ n * τ + B ^ n * B * τ + B ^ n) * ((l : ℝ) ^ N)⁻¹ +
          (B ^ 0 * τ + B ^ 0 * B * τ + B ^ 0) * ((l : ℝ) ^ N)⁻¹ / ‖(a : ℂ_[l])‖ * ‖S n‖ :=
          add_le_add (hC n) (mul_le_mul_of_nonneg_right hCb (norm_nonneg _))
      _ = _ := by rw [inv_pow]; field_simp
  have hz := eq_zero_of_le_pow (norm_nonneg _)
    (add_nonneg hKn (div_nonneg (mul_nonneg hK0 (norm_nonneg _)) (norm_nonneg _)))
    (inv_nonneg.2 hl0.le) (inv_lt_one_of_one_lt₀ hl1) hbound
  exact sub_eq_zero.1 (norm_eq_zero.1 hz)
end GlobalTheory.CoverTrace
