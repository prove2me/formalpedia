-- Prove2me | solution 1 for GlobalTheory.SecondKind.dep_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:56:07.786731+00:00
-- url     : https://prove2.me/submissions/e238e5f2-9252-405c-a1ec-d984a8be7e2d

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_96.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNonzeroFrobVectorResidueZeroProofStatement
import Definitions.hex_18.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZeroStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_da.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZeroStatement
import Definitions.hex_f1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecondKindMatrixMooreDetNeZero
import Theorems.hex_11.hex_f7.Thm_GlobalTheory_SecondKind_fil_sum
import Theorems.hex_c9.hex_ba.Thm_GlobalTheory_SecondKind_fil_smul
import Theorems.hex_00.hex_b8.Thm_GlobalTheory_SecondKind_phiN_apply
import Theorems.hex_75.hex_be.Thm_GlobalTheory_SecondKind_iter_natCast
import Theorems.hex_d4.hex_9a.Thm_GlobalTheory_SecondKind_iter_mul
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_SecondKind_det_mul_mem
import Theorems.hex_49.hex_b7.Thm_GlobalTheory_SecondKind_eq_zero_of_frobeniusImages_mem_filOne
import Theorems.hex_d8.hex_c0.Thm_GlobalTheory_SecondKind_sum_all
import Theorems.hex_04.hex_a7.Thm_GlobalTheory_SecondKind_span_props
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0e.hex_73.Thm_GlobalTheory_PHomCalc_RightAffine_congr
import Theorems.hex_2f.hex_68.Thm_GlobalTheory_PMon_BdRTied_fil_mul
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d5.hex_d1.Thm_GlobalTheory_T_bcrisPlus_frobeniusStable_subring_in_filZero
import Theorems.hex_05.hex_50.Thm_GlobalTheory_T_deRhamPeriodRing_field_tPow_filtration_units
import Theorems.hex_cc.hex_18.Thm_GlobalTheory_T_mooreDeterminant_crisPlus_ne_zero
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.SecondKind
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
namespace GlobalTheory.SecondKind
theorem _root_.solution {AI : LocAinf l P} (T : LocTied l P AI) (h : ℕ) (hh : 2 ≤ h) (lam : Fin h → P.R.BdR)
    (hlam : ∀ j, lam j ∈ Fil P 0) (hind : ∀ c : Fin h → ℚ_[l], ∑ j, c j • lam j ∈ Fil P 1 → c = 0)
    (a : Fin h → P.R.B) (ha0 : a ≠ 0) (haP : ∀ j, Plus T (a j))
    (haφ : ∀ j, P.φB^[h] (a j) = (l : P.R.B) * a j)
    (hs : ∀ i : Fin h, ∑ j, lam j * ev P i (a j) ∈ Fil P 1) (hli : ¬ LinearIndependent ℚ_[l] a) : False := by
  have hB := GlobalTheory.T.deRhamPeriodRing_field_tPow_filtration_units l P AI T
  have hp := GlobalTheory.T.bcrisPlus_frobeniusStable_subring_in_filZero l P AI T
  let V := Submodule.span ℚ_[l] (Set.range a)
  haveI : FiniteDimensional ℚ_[l] V := FiniteDimensional.span_of_finite ℚ_[l] (Set.finite_range a)
  let k := Module.finrank ℚ_[l] V
  let bas : Module.Basis (Fin k) ℚ_[l] V := Module.finBasis ℚ_[l] V
  let b : Fin k → P.R.B := fun m => (bas m : P.R.B)
  have hkh : k < h := by
    have h1 : k ≤ h := (by simpa using finrank_range_le_card (R := ℚ_[l]) a : Set.finrank ℚ_[l] (Set.range a) ≤ h)
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; apply hli
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]; exact h1.symm
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; apply ha0
      have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp h0
      funext j
      have : a j ∈ V := Submodule.subset_span ⟨j, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact this
    · exact h0
  let c : Fin h → Fin k → ℚ_[l] := fun j m => bas.repr ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩ m
  have hac : ∀ j, a j = ∑ m, c j m • b m := by
    intro j
    have := congrArg Subtype.val (bas.sum_repr ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    simpa [c, b] using this.symm
  have hbP : ∀ m, Plus T (b m) ∧ P.φB^[h] (b m) = (l : P.R.B) * b m :=
    fun m => span_props P T h a haP haφ _ (bas m).2
  have hbli : LinearIndependent ℚ_[l] b :=
    bas.linearIndependent.map' V.subtype V.ker_subtype
  have hd := GlobalTheory.T.mooreDeterminant_crisPlus_ne_zero l P AI T h k hkh.le b (fun m => (hbP m).1) (fun m => (hbP m).2) hbli
  let lam' : Fin k → P.R.BdR := fun m => ∑ j, c j m • lam j
  have hlam'0 : ∀ m, lam' m ∈ Fil P 0 := fun m => fil_sum P _ _ fun j _ => fil_smul P _ (hlam j)
  let m0 : Fin k := ⟨0, hk0⟩
  have hm0 : lam' m0 ∉ Fil P 1 := by
    intro hmem
    have hz := hind (fun j => c j m0) hmem
    have hle : Submodule.span ℚ_[l] ((Subtype.val : V → P.R.B) ⁻¹' Set.range a) ≤
        LinearMap.ker (bas.coord m0) := by
      rw [Submodule.span_le]
      rintro x ⟨j, hj⟩
      have hx : x = ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩ := Subtype.ext hj.symm
      subst hx
      show bas.coord m0 _ = 0
      rw [Module.Basis.coord_apply]
      exact congrFun hz j
    rw [Submodule.span_span_coe_preimage] at hle
    have := hle (Submodule.mem_top (x := bas m0))
    rw [LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at this
    exact one_ne_zero this
  have hsum' : ∀ i : ℕ, ∑ m, lam' m * ev P i (b m) ∈ Fil P 1 := by
    intro i
    have e : ∑ j, lam j * ev P i (a j) = ∑ m, lam' m * ev P i (b m) := by
      calc ∑ j, lam j * ev P i (a j) = ∑ j, lam j * evL P i (∑ m, c j m • b m) :=
            Finset.sum_congr rfl fun j _ => by rw [← hac j]; rfl
        _ = ∑ j, ∑ m, (c j m • lam j) * ev P i (b m) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_smul, mul_smul_comm, smul_mul_assoc]; rfl
        _ = ∑ m, lam' m * ev P i (b m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
    rw [← e]; exact sum_all P h (by omega) lam a haφ hs i
  have hdet : ∀ j : ℕ, ev P j (Matrix.of fun i m : Fin k => P.φB^[i] (b m)).det ∈ Fil P 1 := by
    intro j
    let M : Matrix (Fin k) (Fin k) P.R.BdR := Matrix.of fun i m => ev P (j + i) (b m)
    have eM : ev P j (Matrix.of fun i m : Fin k => P.φB^[i] (b m)).det = M.det := by
      have : ev P j = ((P.ιB : P.R.B →+* P.R.BdR).comp (phiN P j)) := by
        funext x; simp [ev, phiN_apply]
      rw [this, RingHom.map_det]
      congr 1
      ext i m
      simp [M, ev, phiN_apply, Function.iterate_add_apply]
    rw [eM]
    have hMv : ∀ i, M.mulVec lam' i ∈ Fil P 1 := by
      intro i
      show ∑ m, M i m * lam' m ∈ Fil P 1
      have e : ∑ m, M i m * lam' m = ∑ m, lam' m * ev P (j + i) (b m) :=
        Finset.sum_congr rfl fun m _ => mul_comm _ _
      rw [e]; exact hsum' (j + i)
    have h1 := det_mul_mem P M (fun i m => hp.2.1 _ (hbP m).1 (j + i)) lam' hMv m0
    obtain ⟨y, hy0, hy⟩ := hB.2.2.2.1 (lam' m0) (hlam'0 m0) hm0
    have := fil_mul P h1 hy0
    rw [mul_assoc, hy, mul_one] at this
    simpa using this
  have hdφ : P.φB^[h] (Matrix.of fun i m : Fin k => P.φB^[i] (b m)).det =
      (l : P.R.B) ^ k * (Matrix.of fun i m : Fin k => P.φB^[i] (b m)).det := by
    rw [← phiN_apply, RingHom.map_det]
    have : (phiN P h).mapMatrix (Matrix.of fun i m : Fin k => P.φB^[i] (b m)) =
        (l : P.R.B) • Matrix.of fun i m : Fin k => P.φB^[i] (b m) := by
      ext i m
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        phiN_apply]
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, (hbP m).2, iter_mul, iter_natCast]
    rw [this, Matrix.det_smul, Fintype.card_fin]
  exact hd (eq_zero_of_frobeniusImages_mem_filOne P T h k hkh _ hdφ hdet)
end GlobalTheory.SecondKind
