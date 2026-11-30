-- Prove2me | solution 1 for GlobalTheory.TensorValue.exists_tval_of_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:15:01.324234+00:00
-- url     : https://prove2.me/submissions/c0319859-cc20-43af-9f67-0d3fdd415df7

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
import Theorems.hex_34.hex_1a.Thm_GlobalTheory_TensorValue_tval_eq
import Theorems.hex_69.hex_4d.Thm_GlobalTheory_TensorValue_exists_good_points
import Theorems.hex_49.hex_b1.Thm_GlobalTheory_TensorValue_exists_slice
import Theorems.hex_0b.hex_7e.Thm_GlobalTheory_TensorValue_transfer
import Theorems.hex_33.hex_b0.Thm_GlobalTheory_TensorValue_interpolation_inverse_matrix_sum_identity
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b0.hex_1e.Thm_Formalism_REAL_diagChar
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TensorValue
open Formalism.L2.LamCM
namespace GlobalTheory.TensorValue
theorem _root_.solution : ∀ (T : Type) [Fintype T] [DecidableEq T] (N : T → ℕ) (la : ∀ t, Fin (N t) → ℕ)
    (K : Type) [Field K] [CharZero K] (G : MvPolynomial (Formalism.L2.LamCM.FrVar N) K),
    (∀ y b : ∀ t, Matrix (Fin (N t)) (Fin (N t)) K, (∀ t, (y t).det ≠ 0) →
      (∀ t, (b t).BlockTriangular id ∧ ∀ i, b t i i ≠ 0) →
      Formalism.L2.LamCM.evalFr G (fun t => y t * b t) = (∏ t, diagChar (la t) (b t)) * Formalism.L2.LamCM.evalFr G y) →
    ∃ x : TIdx la → K, ∀ (S : Type) [CommRing S] (φ : K →+* S) (y : ∀ t, Matrix (Fin (N t)) (Fin (N t)) S),
      Formalism.L2.LamCM.evalFr (MvPolynomial.map φ G) y = tval la (fun I => φ (x I)) y := by
  intro T _ _ N la K _ _ G hG
  choose z hz hA using fun t => exists_good_points (la t) K
  let A : ∀ t, Matrix (Idx (la t)) (Idx (la t)) K := fun t => Matrix.of fun i k => bval (la t) i (z t k)
  let L : ∀ t, Idx (la t) → Matrix (Fin (N t)) (Fin (N t)) K → K :=
    fun t k w => ∑ i, (A t)⁻¹ k i * bval (la t) i w
  let zK : TIdx la → ∀ t, Matrix (Fin (N t)) (Fin (N t)) K := fun J t => z t (J t)
  let Q : (∀ t, Matrix (Fin (N t)) (Fin (N t)) K) → K :=
    fun y => ∑ J : TIdx la, evalFr G (zK J) * ∏ t, L t (J t) (y t)
  let x : TIdx la → K := fun I => ∑ J : TIdx la, evalFr G (zK J) * ∏ t, (A t)⁻¹ (J t) (I t)
  let V : ∀ t, Submodule K (Matrix (Fin (N t)) (Fin (N t)) K → K) :=
    fun t => Submodule.span K (Set.range fun i => bval (la t) i)
  have hxQ : ∀ y, tval la x y = Q y := fun y => by
    rw [tval_eq]
    calc ∑ I : TIdx la, x I * ∏ t, bval (la t) (I t) (y t)
        = ∑ I : TIdx la, ∑ J : TIdx la, evalFr G (zK J) * ∏ t, ((A t)⁻¹ (J t) (I t) * bval (la t) (I t) (y t)) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          simp only [x, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
      _ = ∑ J : TIdx la, evalFr G (zK J) * ∑ I : TIdx la,
            ∏ t, ((A t)⁻¹ (J t) (I t) * bval (la t) (I t) (y t)) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = Q y := by
          simp only [Q, L, Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hLz : ∀ t k k', L t k (z t k') = if k = k' then 1 else 0 := fun t k k' => by
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (A t) ((Matrix.isUnit_iff_isUnit_det _).mp (hA t))) k) k'
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have hQz : ∀ J, Q (zK J) = evalFr G (zK J) := fun J => by
    simp only [Q, zK, hLz]
    rw [Finset.sum_eq_single J]
    · simp
    · intro J' _ hne
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht]), mul_zero]
    · simp
  have hinterp : ∀ t, ∀ h ∈ V t, ∀ w, h w = ∑ k, h (z t k) * L t k w := fun t h hh w => by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hh
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L]
    exact (interpolation_inverse_matrix_sum_identity (A t) (hA t) c fun i => bval (la t) i w).symm
  have hbV : ∀ t (c : Idx (la t) → K), (fun w => ∑ i, c i * bval (la t) i w) ∈ V t := fun t c => by
    have : (fun w => ∑ i, c i * bval (la t) i w) = ∑ i, c i • bval (la t) i := by
      funext w
      simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have key : ∀ s : Finset T, ∀ y : ∀ t, Matrix (Fin (N t)) (Fin (N t)) K, (∀ t, (y t).det ≠ 0) →
      (∀ t ∉ s, ∃ k, y t = z t k) → evalFr G y = Q y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y _ hy
      choose J hJ using fun t => hy t (Finset.notMem_empty t)
      have : y = zK J := funext hJ
      rw [this, hQz]
    | insert a s ha ih =>
      intro y hy hzs
      have hD : (fun w => evalFr G (Function.update y a w) - Q (Function.update y a w)) ∈ V a := by
        refine sub_mem ?_ ?_
        · obtain ⟨c, hc⟩ := exists_slice N la K G hG a y hy
          have : (fun w => evalFr G (Function.update y a w)) = fun w => ∑ i, c i * bval (la a) i w :=
            funext hc
          rw [this]
          exact hbV a c
        · have : (fun w => Q (Function.update y a w)) = ∑ J : TIdx la,
              (evalFr G (zK J) * ∏ t ∈ Finset.univ.erase a, L t (J t) (y t)) • L a (J a) := by
            funext w
            simp only [Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self,
              Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]]
            ring
          rw [this]
          refine Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ ?_
          exact hbV a _
      have h0 : ∀ k, evalFr G (Function.update y a (z a k)) - Q (Function.update y a (z a k)) = 0 := by
        intro k
        rw [sub_eq_zero]
        refine ih _ (fun t => ?_) (fun t ht => ?_)
        · rcases eq_or_ne t a with rfl | h
          · simpa using hz t k
          · simpa [Function.update_of_ne h] using hy t
        · rcases eq_or_ne t a with rfl | h
          · exact ⟨k, by simp⟩
          · rw [Function.update_of_ne h]
            exact hzs t (by simp [h, ht])
      have h1 := hinterp a _ hD (y a)
      simp only [h0, zero_mul, Finset.sum_const_zero, Function.update_eq_self] at h1
      exact sub_eq_zero.mp h1
  refine ⟨x, transfer la G x fun y hy => ?_⟩
  rw [hxQ]
  exact key Finset.univ y hy fun t ht => absurd (Finset.mem_univ t) ht
end GlobalTheory.TensorValue
