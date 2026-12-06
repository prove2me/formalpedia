-- Prove2me | solution 1 for GlobalTheory.T.pairKernelLaw_of_finiteDatumLaw
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:24:53.347078+00:00
-- url     : https://prove2.me/submissions/b7fb5e41-0484-4ec0-a616-0b14eb2b3ccc

import Mathlib
import Definitions.hex_97.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelLawOfFiniteDatumLaw
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_05.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsAre
import Definitions.hex_04.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelLawOfFiniteDatumLawStatement
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Theorems.hex_be.hex_35.Thm_Formalism_BasicNotions_D7_T_mod_cond
import Theorems.hex_6f.hex_12.Thm_Formalism_BasicNotions_D7_T_ne_q
import Theorems.hex_d2.hex_e4.Thm_Formalism_L2_DIV_mem_kills
import Theorems.hex_99.hex_a9.Thm_Formalism_L2_Ker_modulus_pos
import Theorems.hex_72.hex_34.Thm_Formalism_L2_Ker_rank_even
import Theorems.hex_34.hex_a6.Thm_Formalism_L2_Ker_sall_nat
import Theorems.hex_ca.hex_99.Thm_Formalism_L2_Pj_unramBridge_holds
import Theorems.hex_a8.hex_95.Thm_GlobalTheory_AdLat_cap_fv_add
import Theorems.hex_59.hex_fd.Thm_GlobalTheory_AdLat_cap_fv_mem
import Theorems.hex_4c.hex_43.Thm_GlobalTheory_AdLat_cap_fv_nsmul
import Theorems.hex_e3.hex_f9.Thm_GlobalTheory_AdLat_exists_adelic_matrix_of_tower
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_AdLat_lim_nsmul_cancel
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_44.hex_9a.Thm_GlobalTheory_ConjSeries_taylor_fnConj
import Theorems.hex_2b.hex_e6.Thm_GlobalTheory_CurveAlgebraic_integral_j_and_algebraic_data
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_63.hex_a3.Thm_GlobalTheory_EntireTaylor_hasSum_taylor_mono
import Theorems.hex_ae.hex_b0.Thm_GlobalTheory_FourthRootStd_stdOK_of_crv
import Theorems.hex_62.hex_bb.Thm_GlobalTheory_GenusLatCompare_span_smul_le_iff
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_HeckeProduct_finite_ordF
import Theorems.hex_a1.hex_71.Thm_GlobalTheory_HeckeProduct_localIdele_snd_ne
import Theorems.hex_51.hex_fe.Thm_GlobalTheory_HeckeProduct_localIdele_snd_self
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_HeckeProduct_productRule
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_HeckeVal_inc_mem_iff
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_IdealIdele_exists_idele_generator
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_bf.hex_41.Thm_GlobalTheory_InertSign_ThSp_smul
import Theorems.hex_2d.hex_ab.Thm_GlobalTheory_InertSign_delta_ne_zero
import Theorems.hex_bb.hex_4c.Thm_GlobalTheory_InertSign_embT_conj
import Theorems.hex_f2.hex_a9.Thm_GlobalTheory_IntAdeleComplete_integral_separated_complete
import Theorems.hex_99.hex_0e.Thm_GlobalTheory_KerLaw_aa_le
import Theorems.hex_e2.hex_31.Thm_GlobalTheory_KerLaw_brk_eq
import Theorems.hex_04.hex_36.Thm_GlobalTheory_KerLaw_chi_ne
import Theorems.hex_d9.hex_97.Thm_GlobalTheory_KerLaw_coc_smul
import Theorems.hex_66.hex_4b.Thm_GlobalTheory_KerLaw_eNat_mem
import Theorems.hex_63.hex_f7.Thm_GlobalTheory_KerLaw_exists_reps
import Theorems.hex_48.hex_de.Thm_GlobalTheory_KerLaw_hv_leftE
import Theorems.hex_99.hex_f5.Thm_GlobalTheory_KerLaw_int_of_semi
import Theorems.hex_da.hex_a9.Thm_GlobalTheory_KerLaw_leftE_mem
import Theorems.hex_11.hex_94.Thm_GlobalTheory_KerLaw_mem_tw
import Theorems.hex_30.hex_5b.Thm_GlobalTheory_KerLaw_nsmul_mem_tw
import Theorems.hex_7d.hex_d0.Thm_GlobalTheory_KerLaw_nsmul_of_tw
import Theorems.hex_3d.hex_eb.Thm_GlobalTheory_KerLaw_onV_emb
import Theorems.hex_eb.hex_ab.Thm_GlobalTheory_KerLaw_onV_leftE
import Theorems.hex_b4.hex_fd.Thm_GlobalTheory_KerLaw_per_loc
import Theorems.hex_bd.hex_41.Thm_GlobalTheory_KerLaw_per_stab
import Theorems.hex_2f.hex_da.Thm_GlobalTheory_KerLaw_semi_iff
import Theorems.hex_0e.hex_d1.Thm_GlobalTheory_KerLaw_sum_reps_equiv
import Theorems.hex_6f.hex_5f.Thm_GlobalTheory_KerLaw_tw_stab
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_KerLaw_vac_leftE
import Theorems.hex_0c.hex_60.Thm_GlobalTheory_KerLaw_w_add
import Theorems.hex_de.hex_5f.Thm_GlobalTheory_LastSteps_locChar_unit
import Theorems.hex_23.hex_7c.Thm_GlobalTheory_Mem_Col2_WeilVac_thZero_mem
import Theorems.hex_e5.hex_e4.Thm_GlobalTheory_Mem_Col2_afIso_tmul_one
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_e9.hex_37.Thm_GlobalTheory_Mem_NatEqui_chiFac_left
import Theorems.hex_52.hex_7d.Thm_GlobalTheory_Mem_NatEqui_chiFac_ne_zero
import Theorems.hex_6f.hex_86.Thm_GlobalTheory_Mem_NatEqui_chiFac_right
import Theorems.hex_23.hex_21.Thm_GlobalTheory_Mem_NatEqui_chi_smulLat
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_Mem_ReadEx_exists_reads
import Theorems.hex_7b.hex_ae.Thm_GlobalTheory_Mem_ReadEx_le_exp_neg_one
import Theorems.hex_d7.hex_8e.Thm_GlobalTheory_Mem_ReadEx_map_toIdl_eq_one
import Theorems.hex_25.hex_4a.Thm_GlobalTheory_Mem_ReadEx_toIdl_snd
import Theorems.hex_21.hex_26.Thm_GlobalTheory_Mem_ReadTwist_finAf_mem_intU_iff
import Theorems.hex_fa.hex_03.Thm_GlobalTheory_Mem_ReadTwist_local_mem_suppAt
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_Mem_ReadTwist_local_mem_unitIdl
import Theorems.hex_ae.hex_fe.Thm_GlobalTheory_Mem_ReadTwist_mem_qprime_iff
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_Mem_ReadTwist_tameAt
import Theorems.hex_94.hex_21.Thm_GlobalTheory_Mem_ReadTwist_trivOn
import Theorems.hex_9d.hex_03.Thm_GlobalTheory_Mem_UnrAe_finite_ramified
import Theorems.hex_13.hex_da.Thm_GlobalTheory_MomT_CocInt_coc_add_left
import Theorems.hex_bd.hex_dc.Thm_GlobalTheory_MomT_CocInt_coc_zero_left
import Theorems.hex_fd.hex_3d.Thm_GlobalTheory_MuConj_mem_divs_of_mem
import Theorems.hex_5c.hex_db.Thm_GlobalTheory_NormOneUnit_conjP_notMem_QE
import Theorems.hex_c3.hex_9b.Thm_GlobalTheory_NormOneUnit_conjP_notMem_vGs
import Theorems.hex_84.hex_47.Thm_GlobalTheory_NormOneUnit_disjoint_vGs_QE
import Theorems.hex_08.hex_56.Thm_GlobalTheory_NormOneUnit_evP_toRInt
import Theorems.hex_8d.hex_c3.Thm_GlobalTheory_NormOneUnit_exists_quot
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_NormOneUnit_exists_star_ne
import Theorems.hex_8f.hex_f7.Thm_GlobalTheory_NormOneUnit_inf_eq_one
import Theorems.hex_a9.hex_cf.Thm_GlobalTheory_NormOneUnit_locK_tame
import Theorems.hex_9f.hex_fc.Thm_GlobalTheory_NormOneUnit_locK_unr
import Theorems.hex_b1.hex_21.Thm_GlobalTheory_NormOneUnit_split_prod
import Theorems.hex_25.hex_44.Thm_GlobalTheory_NormOneUnit_under_eq_iff
import Theorems.hex_a8.hex_98.Thm_GlobalTheory_NormOneUnit_val_eq_one
import Theorems.hex_db.hex_33.Thm_GlobalTheory_NormOneUnit_valuation_up
import Theorems.hex_87.hex_ef.Thm_GlobalTheory_NormOneUnit_valued_lt_of_mem
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_NormSum_AdLattice_star_eq_conj
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_NormSum_VacMove_inc_int
import Theorems.hex_33.hex_1f.Thm_GlobalTheory_NormSum_VacMove_sgA_mem
import Theorems.hex_e2.hex_b6.Thm_GlobalTheory_NormSum_VacMove_sgA_sgA
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_PeriodTransport_seam_lattices
import Theorems.hex_17.hex_f4.Thm_GlobalTheory_RatEqui_oddEq_of_even
import Theorems.hex_fd.hex_de.Thm_GlobalTheory_RepTrivial_fv_mulVec
import Theorems.hex_ab.hex_d0.Thm_GlobalTheory_RepTrivial_fv_sub
import Theorems.hex_46.hex_8f.Thm_GlobalTheory_RepTrivial_inc_apply
import Theorems.hex_5c.hex_2a.Thm_GlobalTheory_RepTrivial_inc_surjective
import Theorems.hex_fd.hex_c4.Thm_GlobalTheory_RepTrivial_iso_mod
import Theorems.hex_bb.hex_0c.Thm_GlobalTheory_RepTrivial_projective_of_fg
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_RepTrivial_red_apply
import Theorems.hex_97.hex_40.Thm_GlobalTheory_RepTrivial_red_eq_iff
import Theorems.hex_8a.hex_40.Thm_GlobalTheory_RepTrivial_red_surjective
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_RepTrivial_std_fg
import Theorems.hex_33.hex_79.Thm_GlobalTheory_RepTrivial_std_span
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_RepTrivial_sum_one
import Theorems.hex_6b.hex_8b.Thm_GlobalTheory_ShortOwnCompare_level_ne_q
import Theorems.hex_d3.hex_3f.Thm_GlobalTheory_T_columnField_ramificationIdxIn_eq_one
import Theorems.hex_f0.hex_b3.Thm_GlobalTheory_T_det_unitaryStabiliser_selfDualLattice_normOne
import Theorems.hex_3c.hex_dc.Thm_GlobalTheory_T_exists_lift_hermitianIsometryModLevel_selfDual
import Theorems.hex_96.hex_bf.Thm_GlobalTheory_T_memberBadPrimes_no_conjugatePair
import Theorems.hex_83.hex_c4.Thm_GlobalTheory_T_unitaryGroup_weak_approximation_at_primes
import Theorems.hex_3e.hex_f8.Thm_GlobalTheory_ThetaAlgebraic_taylor_algebraic
import Theorems.hex_75.hex_fa.Thm_GlobalTheory_ThetaConj_cj_of_mem
import Theorems.hex_b4.hex_53.Thm_GlobalTheory_ThetaConj_lamConj_eq_self
import Theorems.hex_85.hex_eb.Thm_GlobalTheory_ThetaConj_taylor_mul
import Theorems.hex_0f.hex_f4.Thm_GlobalTheory_ThetaConj_useConj_all
import Theorems.hex_7b.hex_53.Thm_GlobalTheory_ThetaInter_alpha_sq
import Theorems.hex_63.hex_8e.Thm_GlobalTheory_ThetaInter_chi_add_left
import Theorems.hex_85.hex_70.Thm_GlobalTheory_ThetaInter_chi_add_right
import Theorems.hex_24.hex_51.Thm_GlobalTheory_ThetaInter_klat_facts
import Theorems.hex_f2.hex_1b.Thm_GlobalTheory_ThetaInter_opU_comm
import Theorems.hex_ce.hex_da.Thm_GlobalTheory_ThetaInter_opU_mul
import Theorems.hex_bb.hex_0b.Thm_GlobalTheory_ThetaInter_opU_of_fixed
import Theorems.hex_fc.hex_c8.Thm_GlobalTheory_ThetaInter_opU_sum
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_ThetaLevels_levels_closed
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
import Theorems.hex_c9.hex_c1.Thm_GlobalTheory_ThetaMove_Moved_chi_detId_ne_zero
import Theorems.hex_5a.hex_d6.Thm_GlobalTheory_ThetaMove_Moved_iop_mul
import Theorems.hex_b3.hex_72.Thm_GlobalTheory_ThetaMove_Moved_sd_stdL
import Theorems.hex_ac.hex_24.Thm_GlobalTheory_ThetaMove_SeamMoves_alV_eq
import Theorems.hex_d7.hex_73.Thm_GlobalTheory_ThetaMove_SeamMoves_delta_ne_zero
import Theorems.hex_a0.hex_61.Thm_GlobalTheory_ThetaMove_SeamMoves_form_reidx
import Theorems.hex_c4.hex_2b.Thm_GlobalTheory_ThetaMove_SeamMoves_isHerm_formV
import Theorems.hex_a6.hex_61.Thm_GlobalTheory_ThetaMove_Transport_inter_transport
import Theorems.hex_1e.hex_5d.Thm_GlobalTheory_ThetaMove_TwistSd_expS_conjP
import Theorems.hex_28.hex_ee.Thm_GlobalTheory_ThetaMove_expS_bound
import Theorems.hex_d4.hex_c7.Thm_GlobalTheory_ThetaMove_isHerm_HV
import Theorems.hex_8f.hex_93.Thm_GlobalTheory_TrueTheta_approx
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_TrueTheta_approxU
import Theorems.hex_06.hex_4f.Thm_GlobalTheory_TrueTheta_det_mem
import Theorems.hex_3f.hex_d0.Thm_GlobalTheory_TrueTheta_det_one_add
import Theorems.hex_22.hex_0e.Thm_GlobalTheory_TrueTheta_exists_field
import Theorems.hex_bf.hex_c1.Thm_GlobalTheory_TrueTheta_exists_kappa
import Theorems.hex_72.hex_1a.Thm_GlobalTheory_TrueTheta_exists_rat
import Theorems.hex_f9.hex_fa.Thm_GlobalTheory_TrueTheta_fin_denom
import Theorems.hex_c4.hex_d5.Thm_GlobalTheory_TrueTheta_inc_inv_nat
import Theorems.hex_09.hex_b4.Thm_GlobalTheory_TrueTheta_moves_smulLat
import Theorems.hex_b2.hex_d1.Thm_GlobalTheory_TrueTheta_mul_int
import Theorems.hex_4a.hex_4c.Thm_GlobalTheory_TrueTheta_ne_zero_of_like
import Theorems.hex_4e.hex_7d.Thm_GlobalTheory_TwoTorsionPt_exists_point
import Theorems.hex_90.hex_c5.Thm_GlobalTheory_UnRep_StdInhab_hermE_one
import Theorems.hex_03.hex_c8.Thm_GlobalTheory_UnRep_StdInhab_isUnE_one_iff
import Theorems.hex_de.hex_7a.Thm_GlobalTheory_Vacuum_exists_vacuum
import Theorems.hex_43.hex_83.Thm_GlobalTheory_VacuumScalar_Iop_zero
import Theorems.hex_75.hex_db.Thm_GlobalTheory_VacuumScalar_exists_moves
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_VacuumScalar_lattice_facts
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_VacuumScalar_moves_one
import Theorems.hex_c1.hex_c7.Thm_GlobalTheory_VacuumScalar_sd_of_moves
import Theorems.hex_e0.hex_cc.Thm_GlobalTheory_WeilInter_om_iop
import Theorems.hex_89.hex_5c.Thm_GlobalTheory_theta_translation_intertwiner_unitary
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
import Theorems.hex_f9.hex_11.Thm_UpperTheory_Ram_g_notMem_small
import Theorems.hex_6b.hex_53.Thm_UpperTheory_Ram_natCast_notMem_of_coprime
import Theorems.hex_09.hex_f0.Thm_UpperTheory_Small_not_dvd_QS
import Theorems.hex_bb.hex_c3.Thm_UpperTheory_Small_not_mem_of_mod
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Lemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Lemmas
end Formalism.L2.Col
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H NumberField IsDedekindDomain Classical
open GlobalTheory.MomT GlobalTheory.MomT.CocInt GlobalTheory.ThetaMove
noncomputable section
namespace GlobalTheory.KerLaw
section Core
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem semi_tw (hconj : ∀ τ x, X.embC A.σ₀ τ (star x) = starRingEnd ℂ (X.embC A.σ₀ τ x)) {M : Submodule (𝓞 X.E) (HomE X.E a b)}
    (hM : IsSemiChar (HV A.sc) (laV (X.embC A.σ₀) A.δ M) (alV A.d A.sc)) {c : ℕ} (hc : 0 < c) {e : HeightOneSpectrum (𝓞 X.E) → ℤ}
    (he : ∀ Q, e (conjPrime₂ Q) = -e Q) : IsSemiChar (HV A.sc) (laV (X.embC A.σ₀) A.δ (twist₂ M c e)) (alV A.d A.sc) := by
  have h0 : ∀ x ∈ M, ∀ y ∈ M, ∃ n : ℤ, coc A x y = n := fun x hx y hy =>
    (semi_iff (isHerm_HV A.sc) _ _).1 hM (emb A x) ⟨x, hx, rfl⟩ (emb A y) ⟨y, hy, rfl⟩
  refine (semi_iff (isHerm_HV A.sc) _ _).2 ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change ∃ n : ℤ, coc A x y = n
  let I : Ideal (𝓞 X.E) :=
    { carrier := {r | ∀ s : 𝓞 X.E, ∃ n : ℤ, coc A ((s * r) • x) y = n}
      zero_mem' := fun s => ⟨0, by simp [coc_zero_left]⟩
      add_mem' := fun {r r'} hr hr' s => by
        obtain ⟨n, hn⟩ := hr s
        obtain ⟨m, hm⟩ := hr' s
        exact ⟨n + m, by rw [mul_add, add_smul, coc_add_left, hn, hm, Int.cast_add]⟩
      smul_mem' := fun c r hr s => by
        rw [smul_eq_mul, ← mul_assoc]
        exact hr _ }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let Q : HeightOneSpectrum (𝓞 X.E) :=
      ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField X.E)⟩
    have hk : (c : X.E) ^ e Q ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 hc.ne')
    obtain ⟨u, hu, hx⟩ := (mem_locP _ _ _).1 ((mem_tw _ _ _ _).1 hx Q)
    obtain ⟨v, hv, hy⟩ := (mem_locP _ _ _).1 ((mem_tw _ _ _ _).1 hy (conjPrime₂ Q))
    rw [he, zpow_neg, inv_inv] at hy
    have hmem : u * cO X.E v ∈ I := by
      intro s
      obtain ⟨n, hn⟩ := h0 _ (Submodule.smul_mem _ s hx) _ hy
      refine ⟨n, ?_⟩
      rw [← hn]
      have e1 : (s * (u * cO X.E v)) • x =
          (star (algebraMap (𝓞 X.E) X.E v) * (c : X.E) ^ e Q) • (s • u • ((c : X.E) ^ e Q)⁻¹ • x) := by
        rw [← algebraMap_smul X.E s, ← algebraMap_smul X.E u, ← algebraMap_smul X.E (s * _), smul_smul, smul_smul, smul_smul,
          map_mul, map_mul, algebraMap_cO]
        congr 1
        field_simp
      rw [e1, coc_smul A hconj, star_mul', star_star, star_zpow₀, star_natCast, mul_smul, algebraMap_smul]
    rcases hm.isPrime.mem_or_mem (hle hmem) with h' | h'
    · exact hu h'
    · exact hv h'
  have : (1 : 𝓞 X.E) ∈ I := hI ▸ Submodule.mem_top
  simpa using this 1
end Core
end GlobalTheory.KerLaw
end
end
section
open Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaInter
noncomputable section
namespace GlobalTheory.KerLaw
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ}
theorem xiL_stab (hH : IsHerm H) {A B Λ : AddSubgroup V} (hA : IsSemiChar H A α) (hB : IsSemiChar H B α)
    (hΛ : IsSemiChar H Λ α) {SX SA SB : Finset V} (hX : IsReps Λ A SX) (hSA : IsReps B (Λ ⊓ A) SA) (hSB : IsReps Λ B SB)
    (vol : ℝ) {θ : V → ℂ} (hθ : θ ∈ fixedBy H α Λ) {Φ : V → ℂ} (hΦ : InvOn A B Φ) (T : V ≃+ V)
    (tH : ∀ x y, H (T x) (T y) = H x y) (tα : ∀ x, α (T x) = α x) (tA : ∀ x, T x ∈ A ↔ x ∈ A) (tB : ∀ x, T x ∈ B ↔ x ∈ B)
    (tΛ : ∀ x, T x ∈ Λ ↔ x ∈ Λ) (tθ : ∀ z, θ (T z) = θ z) (k : ℂ) (tΦ : ∀ x, Φ (T x) = k * Φ x) (z : V) :
    xiL H α vol SX SA SB Φ θ (T z) = k * xiL H α vol SX SA SB Φ θ z := by
  have tU : ∀ x F w, opU H (T x) F (T w) = opU H x (fun v => F (T v)) w := fun x F w => by
    simp only [opU, tH, map_add]
  have tc : ∀ x y, chi H (T x) (T y) = chi H x y := fun x y => by simp only [chi, altE, tH]
  have invA : ∀ x ∈ A, ∀ y ∈ B, ∀ t ∈ Λ ⊓ A, ∀ l ∈ Λ ⊓ A, l ∈ B →
      Φ (t + l - x) * (brk H y (t + l))⁻¹ = Φ (t - x) * (brk H y t)⁻¹ := fun x hx y hy t ht l hl hl' => by
    rw [add_sub_right_comm, hΦ _ (A.sub_mem ht.2 hx) l hl.2 hl', brk_eq, brk_eq, chi_add_left, int_of_semi hB hl' hy, mul_one]
  have hatT : ∀ x ∈ A, ∀ y ∈ B, hatS H vol SA (fun s => Φ (s - T x)) (T y) = k * hatS H vol SA (fun s => Φ (s - x)) y := by
    intro x hx y hy
    unfold hatS
    rw [← sum_reps_equiv hSA T.toEquiv (fun t => and_congr (tΛ t) (tA t)) (fun t u => by
      change T t - T u ∈ B ↔ _
      rw [← map_sub, tB]) (fun t => Φ (t - T x) * (brk H (T y) t)⁻¹) (invA _ ((tA x).2 hx) _ ((tB y).2 hy))]
    have : ∀ t, Φ (T.toEquiv t - T x) * (brk H (T y) (T.toEquiv t))⁻¹ = k * (Φ (t - x) * (brk H y t)⁻¹) := fun t => by
      change Φ (T t - T x) * (brk H (T y) (T t))⁻¹ = _
      rw [← map_sub, tΦ, brk_eq, brk_eq, tc, mul_assoc]
    simp only [this, ← Finset.mul_sum]
    ring
  have hatL : ∀ x ∈ A, ∀ y ∈ B, ∀ l ∈ A, l ∈ Λ →
      hatS H vol SA (fun s => Φ (s - (x + l))) y = (chi H l y)⁻¹ * hatS H vol SA (fun s => Φ (s - x)) y := by
    intro x hx y hy l hl hl'
    unfold hatS
    rw [← sum_reps_equiv hSA (Equiv.addRight l) (fun t => (Λ ⊓ A).add_mem_cancel_right ⟨hl', hl⟩) (fun t u => by simp)
      (fun t => Φ (t - (x + l)) * (brk H y t)⁻¹) (invA _ (A.add_mem hx hl) _ hy)]
    have : ∀ t, Φ (Equiv.addRight l t - (x + l)) * (brk H y (Equiv.addRight l t))⁻¹ =
        (chi H l y)⁻¹ * (Φ (t - x) * (brk H y t)⁻¹) := fun t => by
      rw [Equiv.coe_addRight, add_sub_add_right_eq_sub, brk_eq, brk_eq, chi_add_left, mul_inv]
      ring
    simp only [this, ← Finset.mul_sum]
    ring
  have invB : ∀ (Ψ : V → ℂ) w, ∀ y ∈ B, ∀ l ∈ B, l ∈ Λ →
      hatS H vol SA Ψ (y + l) * α (y + l) * opU H (y + l) θ w = hatS H vol SA Ψ y * α y * opU H y θ w := by
    intro Ψ w y hy l hl hl'
    have e1 : hatS H vol SA Ψ (y + l) = hatS H vol SA Ψ y := by
      unfold hatS
      congr 2
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [brk_eq, brk_eq, chi_add_right, int_of_semi hΛ (hSA.1 t ht).1 hl', mul_one]
    rw [e1, mul_assoc, w_add hH hB hy hl, funext (hθ l hl'), mul_assoc]
  have xiT : ∀ x ∈ A, ∀ w, xiS H α vol SA SB (fun s => Φ (s - T x)) θ (T w) = k * xiS H α vol SA SB (fun s => Φ (s - x)) θ w := by
    intro x hx w
    unfold xiS sumU
    rw [← sum_reps_equiv hSB T.toEquiv tB (fun t u => by
      change T t - T u ∈ Λ ↔ _
      rw [← map_sub, tΛ]) _ (invB _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    change hatS H vol SA _ (T y) * α (T y) * opU H (T y) θ (T w) = _
    rw [hatT x hx y (hSB.1 y hy), tα, tU, funext tθ]
    ring
  have invX : ∀ w, ∀ x ∈ A, ∀ l ∈ A, l ∈ Λ →
      α (x + l) * opU H (x + l) (xiS H α vol SA SB (fun s => Φ (s - (x + l))) θ) w =
        α x * opU H x (xiS H α vol SA SB (fun s => Φ (s - x)) θ) w := by
    intro w x hx l hl hl'
    rw [w_add hH hA hx hl]
    congr 2
    funext v
    unfold xiS sumU
    rw [opU_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    beta_reduce
    rw [opU_mul, opU_comm hH, hatL x hx y (hSB.1 y hy) l hl hl', opU_of_fixed hΛ hθ hl', opU_mul]
    have h1 := alpha_sq hΛ hl'
    have h2 := chi_ne (H := H) l y
    field_simp
    linear_combination (hatS H vol SA (fun s => Φ (s - x)) y * α y * opU H y θ v) * h1
  unfold xiL
  rw [← sum_reps_equiv hX T.toEquiv tA (fun t u => by
      change T t - T u ∈ Λ ↔ _
      rw [← map_sub, tΛ]) _ (invX _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  change α (T x) * opU H (T x) (xiS H α vol SA SB (fun s => Φ (s - T x)) θ) (T z) = _
  rw [tα, tU, funext (xiT x (hX.1 x hx)), opU_mul]
  ring
end GlobalTheory.KerLaw
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H NumberField IsDedekindDomain Classical
open GlobalTheory.MomT GlobalTheory.MomT.CocInt GlobalTheory.ThetaMove
noncomputable section
namespace GlobalTheory.KerLaw
section Core
variable {X : Fields} (A : Amb X) {a b : ℕ}
variable {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
theorem core (hconj : ∀ τ x, X.embC A.σ₀ τ (star x) = starRingEnd ℂ (X.embC A.σ₀ τ x)) (hδ : A.δ ≠ 0) [Nonempty X.Tau]
    {SS : Finset (HeightOneSpectrum (𝓞 X.E))} {c : ℕ} (hc : 0 < c) (hSS : ∀ P ∈ SS, conjPrime₂ P ∉ SS)
    (hAA : ∀ P ∈ SS, A.AA ≤ localization₂ P.asIdeal (1 : Submodule (𝓞 X.E) X.E))
    (hΛ : IsSemiChar (HV A.sc) (lam A N N') (alV A.d A.sc)) (hfg : (lam A N N').FG) {θ : VCx X.Tau a b → ℂ}
    (hθ : θ ∈ fixedBy (HV A.sc) (alV A.d A.sc) (lam A N N')) {Ξ : HomE X.E a b → ℂ}
    (hΞ : ∀ x, ∀ z ∈ mulLat c (homAt SS N N'), Ξ (x + z) = Ξ x) (γ : UF X.E b) (hγ : gmap γ.1 N' = N')
    (tθ : ∀ z, θ (leftE A a γ.1 z) = θ z) {k : ℂ} (hk : ∀ x, Ξ (γ.1.toLinearMap ∘ₗ x) = k * Ξ x) (z : VCx X.Tau a b) :
    thC (X.embC A.σ₀) A.δ A.d A.sc A.AA SS N N' c Ξ θ (leftE A a γ.1 z) =
      k * thC (X.embC A.σ₀) A.δ A.d A.sc A.AA SS N N' c Ξ θ z := by
  have hcE : (c : X.E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have q1 : ∀ x ∈ per A N N', γ.1.toLinearMap ∘ₗ x ∈ per A N N' := per_stab A _ fun y hy => by
    rw [← hγ]; exact ⟨y, hy, rfl⟩
  have q2 : ∀ x ∈ per A N N', γ.1.symm.toLinearMap ∘ₗ x ∈ per A N N' := per_stab A _ fun y hy => by
    rw [← hγ, mem_gmap] at hy; exact hy
  have tw : ∀ e v, leftE A a γ.1 v ∈ laV (X.embC A.σ₀) A.δ (twist₂ (per A N N') c e) ↔
      v ∈ laV (X.embC A.σ₀) A.δ (twist₂ (per A N N') c e) := fun e =>
    leftE_mem A _ (tw_stab (LinearMap.llcomp X.E _ _ _ γ.1.toLinearMap) q1 c e)
      (tw_stab (LinearMap.llcomp X.E _ _ _ γ.1.symm.toLinearMap) q2 c e)
  have dn : ∀ e : HeightOneSpectrum (𝓞 X.E) → ℤ, (∀ Q, -1 ≤ e Q) → ∀ v ∈ laV (X.embC A.σ₀) A.δ (twist₂ (per A N N') c e),
      c • v ∈ lam A N N' := by
    rintro e he _ ⟨x, hx, rfl⟩
    exact ⟨_, nsmul_of_tw hc he hx, map_nsmul _ _ _⟩
  have dA := dn (fun Q => -expS SS Q) fun Q => by have := expS_bound SS Q; omega
  have dB := dn (expS SS) fun Q => (expS_bound SS Q).1
  refine xiL_stab (isHerm_HV A.sc) (semi_tw A hconj hΛ hc fun Q => by rw [TwistSd.expS_conjP hSS])
    (semi_tw A hconj hΛ hc (TwistSd.expS_conjP hSS)) hΛ (exists_reps hfg hc dA dA)
    (exists_reps hfg hc (fun x hx => nsmul_mem hx.1 c) ?_) (exists_reps hfg hc dB dB) 1 hθ ?_ (leftE A a γ.1)
    (hv_leftE A hconj γ) (fun x => by simp only [alV, alphaQ, Formalism.L2.Th1.H.qOf, hv_leftE A hconj γ]) (tw _) (tw _)
    (leftE_mem A _ q1 q2) tθ k (onV_leftE A hδ _ hk) z
  · rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    exact ⟨_, nsmul_mem_tw hc (fun Q => (expS_bound SS Q).2) hx, map_nsmul _ _ _⟩
  · rintro _ ⟨x, -, rfl⟩ _ - ⟨y, hy, rfl⟩
    rw [← map_add]
    refine (onV_emb A hδ Ξ _).trans ((hΞ x y ⟨(c : X.E)⁻¹ • y, fun P hP => per_loc A (hAA P hP) ?_, ?_⟩).trans (onV_emb A hδ Ξ x).symm)
    · have := (mem_tw _ _ _ _).1 hy P
      rwa [expS, if_pos hP, zpow_one] at this
    · change (c : 𝓞 X.E) • (c : X.E)⁻¹ • y = y
      rw [← algebraMap_smul X.E (c : 𝓞 X.E), map_natCast, smul_smul, mul_inv_cancel₀ hcE, one_smul]
end Core
end GlobalTheory.KerLaw
end
end
section
noncomputable section
namespace Formalism.L2.Pj
open NumberField Formalism.BasicNotions
open scoped Pointwise
end Formalism.L2.Pj
end
end
section
noncomputable section
namespace Formalism.L2.Pj
open NumberField Formalism.BasicNotions
open scoped Pointwise
end Formalism.L2.Pj
end
end
section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdLat Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped TensorProduct Matrix nonZeroDivisors
namespace GlobalTheory.RepTrivial
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
theorem step (hur : Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)) (Λ : GenLat E n) (hU : Λ.Unimod)
    {M M' : ℕ} (hM : 0 < M) (hM' : 0 < M') (hd : M ∣ M') (f : Λ.La →ₗ[𝓞 E] (Fin n → 𝓞 E))
    (hf : IsIsomMod Λ M (red E n M ∘ₗ f)) :
    ∃ f' : Λ.La →ₗ[𝓞 E] (Fin n → 𝓞 E), IsIsomMod Λ M' (red E n M' ∘ₗ f') ∧ ∀ a, ∃ z, f' a = f a + M • z := by
  obtain ⟨k, rfl⟩ := hd
  haveI := projective_of_fg Λ.La (GlobalTheory.GenusLatCompare.isLat_of_unimod Λ hU).1
  obtain ⟨io', h1, h2⟩ := GlobalTheory.T.exists_lift_hermitianIsometryModLevel_selfDual E n M hur hM Λ _ hU hf k (Nat.pos_of_mul_pos_left hM')
  obtain ⟨f', hf'⟩ := Module.projective_lifting_property (red E n (M * k)) io' (red_surjective _)
  refine ⟨f', hf' ▸ h1, fun a => (red_eq_iff _ _ _).1 (funext fun j => ?_)⟩
  exact (h2 a (f' a) (fun j => by rw [← hf', LinearMap.comp_apply, red_apply]) j).symm
end GlobalTheory.RepTrivial
end
end
section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdLat Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped TensorProduct Matrix nonZeroDivisors
namespace GlobalTheory.RepTrivial
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
theorem exists_tower (hur : Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)) (Λ : GenLat E n)
    (hU : Λ.Unimod) {m : ℕ} (hm : 0 < m) (io : Λ.La →ₗ[𝓞 E] StdMod E n m) (hio : IsIsomMod Λ m io) :
    ∃ f : ℕ → (Λ.La →ₗ[𝓞 E] (Fin n → 𝓞 E)), red E n m ∘ₗ f 0 = io ∧
      (∀ j : ℕ, IsIsomMod Λ (m * j.factorial) (red E n (m * j.factorial) ∘ₗ f j)) ∧
      ∀ i j : ℕ, i ≤ j → ∀ a, ∃ z, f j a = f i a + (m * i.factorial) • z := by
  haveI := projective_of_fg Λ.La (GlobalTheory.GenusLatCompare.isLat_of_unimod Λ hU).1
  obtain ⟨f₀, hf₀⟩ := Module.projective_lifting_property (red E n m) io (red_surjective _)
  have hpos : ∀ j : ℕ, 0 < m * j.factorial := fun j => Nat.mul_pos hm j.factorial_pos
  have h0 : IsIsomMod Λ (m * Nat.factorial 0) (red E n (m * Nat.factorial 0) ∘ₗ f₀) := by
    have : ∀ M, M = m → IsIsomMod Λ M (red E n M ∘ₗ f₀) := by
      rintro _ rfl
      exact hf₀ ▸ hio
    exact this _ (by simp)
  choose st h1 h2 using fun (j : ℕ) (f : Λ.La →ₗ[𝓞 E] (Fin n → 𝓞 E))
    (hf : IsIsomMod Λ (m * j.factorial) (red E n (m * j.factorial) ∘ₗ f)) =>
    step hur Λ hU (hpos j) (hpos (j + 1))
      (Nat.mul_dvd_mul_left m (Nat.factorial_dvd_factorial j.le_succ)) f hf
  let s : ∀ j : ℕ, {f : Λ.La →ₗ[𝓞 E] (Fin n → 𝓞 E) //
      IsIsomMod Λ (m * j.factorial) (red E n (m * j.factorial) ∘ₗ f)} :=
    fun j => Nat.rec ⟨f₀, h0⟩ (fun j p => ⟨st j p.1 p.2, h1 j p.1 p.2⟩) j
  refine ⟨fun j => (s j).1, hf₀, fun j => (s j).2, fun i j hij a => ?_⟩
  induction j, hij using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ j hij ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨w, hw⟩ := h2 j (s j).1 (s j).2 a
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hij
    refine ⟨z + c • w, ?_⟩
    change st j (s j).1 (s j).2 a = _
    rw [hw, smul_add, smul_smul, mul_assoc, ← hc, ← add_assoc]
    exact congrArg (· + _) hz
end GlobalTheory.RepTrivial
end
end
section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdLat Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped TensorProduct Matrix nonZeroDivisors
namespace GlobalTheory.RepTrivial
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
theorem exists_adelic (hur : Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)) (Λ : GenLat E n)
    (hU : Λ.Unimod) {m : ℕ} (hm : 0 < m) (io : Λ.La →ₗ[𝓞 E] StdMod E n m) (hio : IsIsomMod Λ m io) :
    ∃ g : GL (Fin n) (RA (maximalRealSubfield E) E),
      g.1.mulVec '' (hat (maximalRealSubfield E) (Λ.La : Set (Fin n → E))) =
        hat (maximalRealSubfield E) (stdLat E n : Set (Fin n → E)) ∧
      GlobalTheory.UnRep.IsUnA (IsCMField.complexConj E) (1 : Matrix (Fin n) (Fin n) E) g.1 ∧
      ∀ (v : Λ.La) (x : Fin n → 𝓞 E), io v = red E n m x →
        ∃ w ∈ hat (maximalRealSubfield E) (stdLat E n : Set (Fin n → E)),
          g.1 *ᵥ fv (maximalRealSubfield E) (v : Fin n → E) =
            fv (maximalRealSubfield E) (fun j => (x j : E)) + m • w := by
  obtain ⟨f, h0, hiso, hcomp⟩ := exists_tower hur Λ hU hm io hio
  obtain ⟨hfg, hsp⟩ := GlobalTheory.GenusLatCompare.isLat_of_unimod Λ hU
  have hfac : ∀ N : ℕ, 0 < N → ∃ k, m * N.factorial = N * k := fun N hN =>
    Dvd.dvd.mul_left (Nat.dvd_factorial hN le_rfl) m
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_adelic_matrix_of_tower (maximalRealSubfield E) E n Λ.La (stdLat E n)
    (fun N => inc E n ∘ₗ f N) hfg hsp std_fg std_span
    (fun N k hN hk a => by
      obtain ⟨z, hz⟩ := hcomp N (N * k) (Nat.le_mul_of_pos_right N hk) a
      obtain ⟨c, hc⟩ := hfac N hN
      refine ⟨inc E n (c • z), ?_⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, hc, map_add, mul_smul, map_nsmul])
    (fun N hN => by
      obtain ⟨c, hc⟩ := hfac N hN
      have := hiso N
      rw [hc] at this
      exact iso_mod Λ _ this)
  refine ⟨g, hg1, hg3 (IsCMField.complexConj E) 1 1 (fun x hx y hy => ?_) fun N hN x y => ?_, fun v x hx => ?_⟩
  · obtain ⟨x, hx'⟩ := inc_surjective ⟨x, hx⟩
    obtain ⟨y, hy'⟩ := inc_surjective ⟨y, hy⟩
    cases hx'
    cases hy'
    rw [sum_one, FractionalIdeal.mem_one_iff]
    refine ⟨∑ a, x a * IsCMField.ringOfIntegersComplexConj E (y a), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, ← IsCMField.coe_ringOfIntegersComplexConj]
  · obtain ⟨c, hc⟩ := hfac N hN
    obtain ⟨b, hb⟩ := (hiso N).2.2 x y (f N x) (f N y) (fun _ => rfl) fun _ => rfl
    refine ⟨((-(c * b) : 𝓞 E) : E), (FractionalIdeal.mem_one_iff _).2 ⟨_, rfl⟩, ?_⟩
    rw [sum_one, sum_one, nsmul_eq_mul]
    rw [hc] at hb
    simp only [LinearMap.comp_apply, inc_apply]
    push_cast at hb ⊢
    linear_combination -hb
  · obtain ⟨w, hw, e⟩ := hg2 m hm v
    obtain ⟨z, hz⟩ := hcomp 0 m (Nat.zero_le m) v
    obtain ⟨z', hz'⟩ := (red_eq_iff m (f 0 v) x).1 (by rw [← hx, ← h0]; rfl)
    refine ⟨fv _ (inc E n (z' + z) : Fin n → E) + w, add_mem (cap_fv_mem _ _ _ (inc E n _).2) hw, ?_⟩
    have e1 : f m v = x + m • (z' + z) := by
      rw [hz, hz', smul_add, add_assoc]
      simp
    rw [e, LinearMap.comp_apply, e1, map_add, map_nsmul, Submodule.coe_add, AddSubmonoidClass.coe_nsmul,
      cap_fv_add, cap_fv_nsmul, smul_add, add_assoc]
    rfl
end GlobalTheory.RepTrivial
end
end
section
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdLat Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped TensorProduct Matrix nonZeroDivisors
namespace GlobalTheory.RepTrivial
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
theorem repExists : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), RepExists E n := by
  intro E _ _ _ n hur m bad hm hbad Λ io hU hio
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_adelic hur Λ hU hm io hio
  have hinv : ∀ z, (g⁻¹).1 *ᵥ (g.1 *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hinv' : ∀ z, g.1 *ᵥ ((g⁻¹).1 *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hherm : GlobalTheory.UnRep.IsHermForm (IsCMField.complexConj E) (1 : Matrix (Fin n) (Fin n) E) :=
    ⟨IsCMField.complexConj_apply_apply E, IsCMField.complexConj_ne_one E, fun a b => by
      simp [Matrix.one_apply, eq_comm], by simp⟩
  obtain ⟨γ, hγ, t, ht, hc⟩ := GlobalTheory.T.unitaryGroup_weak_approximation_at_primes (maximalRealSubfield E) E (IsCMField.complexConj E) n 1 hherm
    (Algebra.IsQuadraticExtension.finrank_eq_two _ _) (stdLat E n) std_fg std_span g⁻¹ (m * bad) m
    (fun x y => by rw [← hg2, hinv', hinv']) (Nat.mul_pos hm hbad) hm
  have hrat := (hat_rational_points_and_approx (maximalRealSubfield E) E n (stdLat E n) std_fg std_span).1
  have hgv : ∀ v ∈ Λ.La, g.1 *ᵥ fv (maximalRealSubfield E) v ∈
      hat (maximalRealSubfield E) (stdLat E n : Set (Fin n → E)) := fun v hv => by
    rw [← SetLike.mem_coe, ← hg1]
    exact ⟨_, cap_fv_mem _ _ v hv, rfl⟩
  have key : ∀ v ∈ Λ.La, ∃ w ∈ hat (maximalRealSubfield E) (stdLat E n : Set (Fin n → E)),
      t • fv (maximalRealSubfield E) (γ.1 *ᵥ v) = t • (g.1 *ᵥ fv (maximalRealSubfield E) v) + m • w := by
    intro v hv
    obtain ⟨w, hw, e⟩ := hc _ (hgv v hv)
    refine ⟨w, hw, ?_⟩
    rw [← e, ← Matrix.mulVec_mulVec, hinv, ← fv_mulVec, smul_sub]
    abel
  have h1 : ∀ v ∈ Λ.La, t • γ.1 *ᵥ v ∈ stdLat E n := fun v hv => by
    obtain ⟨w, hw, e⟩ := key v hv
    rw [← hrat, cap_fv_nsmul, e]
    exact add_mem (nsmul_mem (hgv v hv) _) (nsmul_mem hw _)
  have h2 : ∀ x ∈ stdLat E n, t • x ∈ (actLat γ.1 Λ).La := fun x hx => by
    have hx' : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ (t • x)) = t • x := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    refine ⟨(γ⁻¹).1 *ᵥ (t • x), (hU _).2 fun w hw => ?_, hx'⟩
    have e := hγ w ((γ⁻¹).1 *ᵥ (t • x))
    rw [hx', GlobalTheory.UnRep.StdInhab.hermE_one, GlobalTheory.UnRep.StdInhab.hermE_one] at e
    obtain ⟨a, ha⟩ := inc_surjective ⟨_, h1 w hw⟩
    obtain ⟨b, hb⟩ := inc_surjective ⟨_, hx⟩
    refine ⟨∑ j, a j * IsCMField.ringOfIntegersComplexConj E (b j), ?_⟩
    simp only [mul_comm (IsCMField.complexConj E _)]
    rw [← e, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha' : (a j : E) = t • (γ.1 *ᵥ w) j := congrFun (congrArg Subtype.val ha) j
    have hb' : (b j : E) = x j := congrFun (congrArg Subtype.val hb) j
    rw [map_mul]
    change (a j : E) * ((IsCMField.ringOfIntegersComplexConj E (b j) : 𝓞 E) : E) = _
    rw [IsCMField.coe_ringOfIntegersComplexConj, ha', hb', Pi.smul_apply, map_nsmul, smul_mul_assoc,
      mul_smul_comm]
  have htriv : ∀ s, t.Coprime s → (actLat γ.1 Λ).TrivAt s := fun s hs =>
    ⟨t, hs, (GlobalTheory.GenusLatCompare.span_smul_le_iff _ _ _).2 (by
      rintro _ ⟨v, hv, rfl⟩
      exact h1 v hv), (GlobalTheory.GenusLatCompare.span_smul_le_iff _ _ _).2 h2⟩
  refine ⟨γ.1, ?_, htriv _ ht.coprime_mul_left_right, htriv _ ht.coprime_mul_right_right, fun v x hx => ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← (GlobalTheory.UnRep.StdInhab.isUnE_one_iff _ _).1 hγ i j]
    rfl
  · obtain ⟨w, hw, e⟩ := key v v.2
    obtain ⟨w', hw', e'⟩ := hg3 v x (funext hx)
    have hME : (m : E) ≠ 0 := by exact_mod_cast hm.ne'
    set u : Fin n → E := (m : E)⁻¹ • (t • (γ.1 *ᵥ (v : Fin n → E) - fun j => (x j : E))) with hu
    have hmu : m • u = t • (γ.1 *ᵥ (v : Fin n → E) - fun j => (x j : E)) := by
      rw [hu, ← Nat.cast_smul_eq_nsmul E m, smul_smul, mul_inv_cancel₀ hME, one_smul]
    have e2 : fv (maximalRealSubfield E) u = t • w' + w := by
      refine lim_nsmul_cancel (maximalRealSubfield E) hm ?_
      rw [← cap_fv_nsmul, hmu, cap_fv_nsmul, fv_sub, smul_sub, e, e', smul_add, smul_add, smul_comm t m]
      abel
    have hu' : u ∈ stdLat E n := by
      rw [← hrat, e2]
      exact add_mem (nsmul_mem hw' _) hw
    obtain ⟨b, hb⟩ := inc_surjective ⟨_, hu'⟩
    refine ⟨t, ht.coprime_mul_right_right, fun j => ⟨b j, ?_⟩⟩
    have hb' : (b j : E) = u j := congrFun (congrArg Subtype.val hb) j
    have := congrFun hmu j
    simp only [Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul] at this
    rw [hb']
    exact this.symm
end GlobalTheory.RepTrivial
end
end
section
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField
open scoped Matrix
namespace GlobalTheory.RepEqAt
section General
open Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem exists_triv (hur : Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)) {n : ℕ} (hn : 0 < n)
    (Λ : GenLat E N) (hU : Λ.Unimod) :
    ∃ γ : Matrix (Fin N) (Fin N) E, IsUnitaryM γ ∧ ∃ k : ℕ, Nat.Coprime k n ∧
      (∀ v ∈ Λ.La, k • (γ *ᵥ v) ∈ Formalism.L2.Pj.stdLat E N) ∧
      ∀ x ∈ Formalism.L2.Pj.stdLat E N, ∃ v ∈ Λ.La, γ *ᵥ v = k • x := by
  have hsub : ∀ a b : 𝓞 E ⧸ Ideal.span {((1 : ℕ) : 𝓞 E)}, a = b := fun a b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨a - b, by simp⟩)
  have hiso : IsIsomMod Λ 1 0 := by
    refine ⟨fun y => ⟨0, funext fun j => hsub _ _⟩, fun v => ⟨fun _ => ⟨v, v.2, by simp⟩, fun _ => rfl⟩,
      fun v w x y _ _ => ?_⟩
    obtain ⟨a, ha⟩ := (hU w).1 w.2 v v.2
    refine ⟨a - ∑ j, x j * IsCMField.ringOfIntegersComplexConj E (y j), ?_⟩
    have e1 : ∑ j, (v : Fin N → E) j * IsCMField.complexConj E ((w : Fin N → E) j) = (a : E) := by
      refine Eq.trans ?_ ha.symm
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e2 : ∑ j, (x j : E) * IsCMField.complexConj E (y j : E) =
        ((∑ j, x j * IsCMField.ringOfIntegersComplexConj E (y j) : 𝓞 E) : E) := by
      change _ = algebraMap (𝓞 E) E _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← IsCMField.coe_ringOfIntegersComplexConj]
    rw [e1, e2, Nat.cast_one, one_mul]
    exact (map_sub (algebraMap (𝓞 E) E) _ _).symm
  obtain ⟨γ, hγ, ⟨k, hk, h1, h2⟩, -⟩ :=
    GlobalTheory.RepTrivial.repExists E N hur 1 n one_pos hn Λ 0 hU hiso
  rw [GlobalTheory.GenusLatCompare.span_smul_le_iff] at h1 h2
  exact ⟨γ, hγ, k, hk, fun v hv => h1 _ ⟨v, hv, rfl⟩, fun x hx => h2 x hx⟩
end General
end GlobalTheory.RepEqAt
end
end
section
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField
open scoped Matrix
namespace GlobalTheory.RepEqAt
theorem repExS (D : D7) : GL3Theta.repExS D := by
  letI := D.host.cmStar
  intro n hn N L L₀
  have hur := Formalism.L2.Pj.unramBridge D.host.E (Formalism.L2.Pj.cmUnram_conj D)
  have hst : ∀ x : D.host.E, star x = IsCMField.complexConj D.host.E x := fun _ => rfl
  have hU : ∀ M : SDLat D.host.E N, (⟨M.1⟩ : Formalism.L2.Pj.GenLat D.host.E N).Unimod := fun M v => by
    refine (M.2.2.2 v).trans (forall₂_congr fun w _ => ?_)
    have e : ∀ x y : Fin N → D.host.E, IsCMField.complexConj D.host.E (stdH D.host.E N x y) =
        stdH D.host.E N y x := fun x y => by
      rw [← hst]
      simp [stdH, mul_comm]
    have c : ∀ x y : Fin N → D.host.E, stdH D.host.E N x y ∈ (algebraMap (𝓞 D.host.E) D.host.E).range →
        stdH D.host.E N y x ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
      rintro x y ⟨a, ha⟩
      refine ⟨IsCMField.ringOfIntegersComplexConj D.host.E a, ?_⟩
      rw [← e, ← ha]
      exact IsCMField.coe_ringOfIntegersComplexConj D.host.E a
    exact ⟨c w v, c v w⟩
  have hun : ∀ γ : Matrix (Fin N) (Fin N) D.host.E, GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence.IsUnitaryM γ →
      γ ∈ Matrix.unitaryGroup (Fin N) D.host.E := fun γ h => Matrix.mem_unitaryGroup_iff'.2 h
  obtain ⟨γ, hγ, k, hk, h1, h2⟩ := exists_triv hur hn _ (hU L)
  obtain ⟨δ, hδ, l, hl, h3, h4⟩ := exists_triv hur hn _ (hU L₀)
  have hδ1 : star δ * δ = 1 := Matrix.mem_unitaryGroup_iff'.1 (hun δ hδ)
  have hγ1 : star γ * γ = 1 := Matrix.mem_unitaryGroup_iff'.1 (hun γ hγ)
  have hinv : ∀ v, star δ *ᵥ (δ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, hδ1, Matrix.one_mulVec]
  refine ⟨⟨star δ * γ, mul_mem (Unitary.star_mem (hun δ hδ)) (hun γ hγ)⟩, k * l,
    Nat.Coprime.mul_left hk hl, ?_, fun x hx => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, e⟩ := h4 _ (h1 v hv)
    have : ((k * l : ℕ) : D.host.E) • ((star δ * γ) *ᵥ v) = u := by
      rw [← hinv u, e, Nat.cast_smul_eq_nsmul, ← Matrix.mulVec_mulVec, smul_smul, mul_comm l k,
        Matrix.mulVec_smul]
    exact this ▸ hu
  · obtain ⟨u, hu, e⟩ := h2 _ (h3 x hx)
    refine ⟨u, hu, ?_⟩
    change (star δ * γ) *ᵥ u = _
    rw [← Matrix.mulVec_mulVec, e, smul_smul, Matrix.mulVec_smul, hinv, Nat.cast_smul_eq_nsmul]
end GlobalTheory.RepEqAt
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TrueTheta
theorem exists_moves_of_selfDual : ∀ (D : D7) (N : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)), SD D L → ∃ g : GA D N, Moves D (g : GL (Fin N) (AE D)) L := by
  intro D N L hL
  letI := D.host.cmStar
  obtain ⟨m, hm2, hm⟩ : ∃ m : ℕ, 2 ≤ m ∧ ∀ x ∈ L, ∀ i, (m : AE D) * inc D (x i) ∈ OhE D := by
    obtain ⟨S, hS⟩ := hL.1
    obtain ⟨m, h0, hm⟩ := fin_denom D (fun p : S × Fin N => inc D ((p.1 : Fin N → D.host.E) p.2))
    refine ⟨2 * m, by omega, fun x hx i => ?_⟩
    rw [Nat.cast_mul, mul_assoc]
    refine mul_mem (natCast_mem _ 2) ?_
    rw [← hS] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hm (⟨x, hx⟩, i)
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, map_add, mul_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Pi.smul_apply, Algebra.smul_def, map_mul, mul_left_comm]
      exact mul_mem (VacMove.inc_int D a) hx
  obtain ⟨γ, s, hs, h1, -⟩ := GlobalTheory.RepEqAt.repExS D m (by omega) N ⟨L, hL⟩
    ⟨stdL D N, GlobalTheory.VacuumScalar.sd_of_moves (GlobalTheory.VacuumScalar.moves_one D N)⟩
  have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hs; omega)
  obtain ⟨hsep, hcpl⟩ := GlobalTheory.IntAdeleComplete.integral_separated_complete D
  obtain ⟨f₀, hf₀, hff₀, ⟨w, hw, hfw⟩, h3⟩ := GlobalTheory.IdealIdele.exists_idem (OhE D) hsep hcpl m (by omega)
  obtain ⟨v, hv, hfv⟩ := h3 s hs0 hs.symm
  have hv' := congrArg (sgA D) hfv
  rw [map_sub, map_one, map_mul, map_natCast] at hv'
  have hff' : sgA D f₀ * sgA D f₀ = sgA D f₀ := by rw [← map_mul, hff₀]
  obtain ⟨e, he, hse, ⟨v₁, hv₁, e1⟩, w₁, hw₁, e2⟩ : ∃ e : AE D, e * e = e ∧ sgA D e = e ∧
      (∃ v ∈ OhE D, e = (s : AE D) * v) ∧ ∃ w ∈ OhE D, 1 - e = (m : AE D) * w := by
    refine ⟨1 - f₀ * sgA D f₀, ?_, ?_, ⟨v + f₀ * sgA D v, add_mem hv (mul_mem hf₀ (VacMove.sgA_mem D hv)), ?_⟩,
      w * sgA D f₀, mul_mem hw (VacMove.sgA_mem D hf₀), ?_⟩
    · linear_combination (sgA D f₀ * sgA D f₀) * hff₀ + f₀ * hff'
    · rw [map_sub, map_one, map_mul, VacMove.sgA_sgA, mul_comm]
    · linear_combination hfv + f₀ * hv'
    · linear_combination sgA D f₀ * hfw
  obtain ⟨γA, hγ⟩ := exists_rat γ
  obtain ⟨M, hM⟩ := GlobalTheory.VacuumScalar.exists_moves (GlobalTheory.VacuumScalar.cutG e he hse γA)⁻¹
  have hMs := GlobalTheory.VacuumScalar.sd_of_moves hM
  have hle : L ≤ M := by
    intro x hx
    rw [hM x]
    intro i
    rw [Subgroup.coe_inv, inv_inv]
    change ((e • ((γA : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) + (1 - e) • 1).mulVec _) i ∈ _
    have hγ' : ((γA : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) = _ := hγ
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hγ', Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, e2]
    have t1 := (RingHom.map_mulVec (inc D) (γ : Matrix (Fin N) (Fin N) D.host.E) x i).symm
    have t2 := (GlobalTheory.VacuumScalar.moves_one D N _).1 (h1 _ ⟨x, hx, rfl⟩) i
    rw [OneMemClass.coe_one, inv_one, Units.val_one, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul,
      map_natCast] at t2
    refine add_mem ?_ ?_
    · rw [e1, mul_comm (s : AE D), mul_assoc]
      refine mul_mem hv₁ ?_
      convert t2 using 2
      exact t1
    · rw [mul_comm (m : AE D), mul_assoc]
      exact mul_mem hw₁ (hm x hx i)
  have : L = M := le_antisymm hle fun y hy => (hL.2.2 y).2 fun x hx => (hMs.2.2 y).1 hy x (hle hx)
  exact ⟨_, this ▸ hM⟩
end GlobalTheory.TrueTheta
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaMove.Moved
namespace GlobalTheory.Mem.NatEqui
variable {D : D7}
theorem sd_smulLat {n : ℕ} {L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (hL : SD D L) : letI := D.host.cmStar
    ∀ γ : Matrix.unitaryGroup (Fin n) D.host.E, SD D (SDLat.smulLat (γ : Matrix (Fin n) (Fin n) D.host.E) L) := by
  intro γ
  obtain ⟨g, hg⟩ := GlobalTheory.TrueTheta.exists_moves_of_selfDual D n L hL
  obtain ⟨γA, hγ⟩ := GlobalTheory.TrueTheta.exists_rat γ
  exact GlobalTheory.VacuumScalar.sd_of_moves (GlobalTheory.TrueTheta.moves_smulLat hγ hg)
end GlobalTheory.Mem.NatEqui
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TrueTheta
theorem idele_ideal_laws : ∀ (D : D7), (∀ (u v : (AE D)ˣ) (𝔞 𝔟 : IdE D), (∀ a, a ∈ 𝔞 ↔ ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) → (∀ a, a ∈ 𝔟 ↔ ((v⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) → ∀ a, a ∈ 𝔞 * 𝔟 ↔ (((u * v)⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) ∧ (∀ (u v : (AE D)ˣ), (∀ a, ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D ↔ ((v⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) → IntU D (u * v⁻¹)) ∧ (∀ 𝔞 : IdE D, N1 D 𝔞 → ∃ u : (AE D)ˣ, ∀ a, a ∈ 𝔞 ↔ ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) := by
  intro D
  refine ⟨fun u v 𝔞 𝔟 hu hv a => ⟨fun ha => ?_, fun ha => ?_⟩, ?_, ?_⟩
  · refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => ?_
    · have := mul_mem ((hu x).1 hx) ((hv y).1 hy)
      rw [mul_inv, Units.val_mul, map_mul]
      convert this using 1
      ring
    · rw [map_add, mul_add]; exact add_mem hx hy
  · obtain ⟨k₁, hk₁, h₁⟩ := GlobalTheory.HeckeVal.exists_denom D ((u⁻¹ : (AE D)ˣ) : AE D)
    obtain ⟨k₂, hk₂, h₂⟩ := GlobalTheory.HeckeVal.exists_denom D (u : AE D)
    rw [mul_inv, Units.val_mul] at ha
    obtain ⟨b, s, hs, e1⟩ := approxU D u 1 (Nat.mul_pos hk₁ hk₂)
    obtain ⟨c, t, ht, e2⟩ := approxU D v (((u⁻¹ : (AE D)ˣ) : AE D) * ((v⁻¹ : (AE D)ˣ) : AE D) * inc D a)
      (Nat.mul_pos hk₁ hk₂)
    have hb : b ∈ 𝔞 := (hu b).2 (e1 ▸ add_mem (one_mem _) (mul_mem (natCast_mem _ _) hs))
    have hc : c ∈ 𝔟 := (hv c).2 (e2 ▸ add_mem ha (mul_mem (natCast_mem _ _) ht))
    have hk : (k₁ : D.host.E) ∈ 𝔞 := (hu _).2 (by rw [map_natCast, mul_comm]; exact h₁)
    have hr : (k₁ : D.host.E)⁻¹ * (a - b * c) ∈ 𝔟 := by
      rw [hv]
      have := neg_mem (mul_mem h₂ (add_mem (add_mem (mul_mem hs ha) ht) (mul_mem (natCast_mem _ (k₁ * k₂)) (mul_mem hs ht))))
      convert this using 1
      have h := inc_inv_nat D hk₁
      have h' := u.mul_inv
      have eb : inc D b = u * (1 + ((k₁ * k₂ : ℕ) : AE D) * s) := by rw [← e1, Units.mul_inv_cancel_left]
      rw [map_mul, map_sub, map_mul, mul_left_comm, mul_sub, mul_left_comm _ (inc D b), e2, eb]
      push_cast
      generalize ((u⁻¹ : (AE D)ˣ) : AE D) = u' at *
      generalize ((v⁻¹ : (AE D)ˣ) : AE D) = v' at *
      linear_combination (-(k₂ * u * (s * (u' * v' * inc D a) + t + k₁ * k₂ * (s * t)))) * h -
        inc D (k₁ : D.host.E)⁻¹ * v' * inc D a * h'
    have := add_mem (Submodule.mul_mem_mul hk hr) (Submodule.mul_mem_mul hb hc)
    rwa [mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hk₁.ne'), sub_add_cancel] at this
  · have key : ∀ u v : (AE D)ˣ, (∀ a, ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D →
        ((v⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) → ((u * v⁻¹ : (AE D)ˣ) : AE D) ∈ OhE D := by
      intro u v h
      obtain ⟨k, hk, h₁⟩ := GlobalTheory.HeckeVal.exists_denom D ((u * v⁻¹ : (AE D)ˣ) : AE D)
      obtain ⟨b, s, hs, e1⟩ := approxU D u 1 hk
      have eb : inc D b = u * (1 + (k : AE D) * s) := by rw [← e1, Units.mul_inv_cancel_left]
      have := sub_mem (h b (e1 ▸ add_mem (one_mem _) (mul_mem (natCast_mem _ _) hs))) (mul_mem h₁ hs)
      convert this using 1
      rw [eb, Units.val_mul]
      ring
    intro u v h
    refine ⟨key u v fun a => (h a).1, ?_⟩
    rw [mul_inv_rev, inv_inv]
    exact key v u fun a => (h a).2
  · rintro 𝔞 ⟨𝔟, -, hab⟩
    have hint : ∀ x ∈ 𝔞, ∀ y ∈ 𝔟, IsIntegral ℤ (x * y) := fun x hx y hy => by
      have := Submodule.mul_mem_mul hx hy
      rw [hab, Submodule.mem_one] at this
      obtain ⟨r, hr⟩ := this
      rw [← hr]; exact r.isIntegral_coe
    have h1 : (1 : D.host.E) ∈ 𝔞 * 𝔟 := by rw [hab, Submodule.mem_one]; exact ⟨1, map_one _⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, h0⟩ : ∃ a ∈ 𝔞, ∃ b ∈ 𝔟, a * b ≠ 0 := by
      by_contra h
      push_neg at h
      exact one_ne_zero (Submodule.mul_induction_on (C := fun x => x = 0) h1 h fun x y hx hy => by rw [hx, hy, add_zero])
    have hb0 : b₀ ≠ 0 := right_ne_zero_of_mul h0
    let B : Ideal (𝓞 D.host.E) := Submodule.comap (LinearMap.toSpanSingleton (𝓞 D.host.E) D.host.E b₀⁻¹) 𝔞
    have hB : ∀ r : 𝓞 D.host.E, r ∈ B ↔ (r : D.host.E) * b₀⁻¹ ∈ 𝔞 := fun r => Iff.rfl
    have hBa : ∀ a ∈ 𝔞, ∃ r : 𝓞 D.host.E, r ∈ B ∧ (r : D.host.E) = a * b₀ := fun a ha => by
      refine ⟨⟨a * b₀, hint a ha b₀ hb₀⟩, (hB _).2 ?_, rfl⟩
      change a * b₀ * b₀⁻¹ ∈ 𝔞
      rwa [mul_inv_cancel_right₀ hb0]
    obtain ⟨y, y1, k, b, w, hb, hw, ey⟩ := GlobalTheory.IdealIdele.exists_idele_generator D B (fun h => by
      obtain ⟨r, hr, e⟩ := hBa a₀ ha₀
      rw [h, Ideal.mem_bot] at hr
      exact h0 (by rw [← e, hr]; rfl))
    refine ⟨y * (Units.map (inc D).toMonoidHom (Units.mk0 b₀ hb0))⁻¹, fun a => ?_⟩
    rw [mul_inv, inv_inv, Units.val_mul]
    change _ ↔ ((y⁻¹ : (AE D)ˣ) : AE D) * inc D b₀ * inc D a ∈ OhE D
    rw [mul_assoc, ← map_mul, mul_comm b₀]
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨r, hr, e⟩ := hBa a ha
      rw [← e]; exact y1 r hr
    have hβ : ∀ β ∈ 𝔟, IsIntegral ℤ (β * a) := fun β hβ => by
      rw [← GlobalTheory.HeckeVal.inc_mem_iff]
      have : inc D (β * a) = (∑ i, inc D ((b i : D.host.E) * b₀⁻¹ * β) * w i) *
          (((y⁻¹ : (AE D)ˣ) : AE D) * inc D (a * b₀)) := by
        have e : ∑ i, inc D ((b i : D.host.E) * b₀⁻¹ * β) * w i = y * inc D (b₀⁻¹ * β) := by
          rw [ey, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, map_mul]; ring
        rw [e, mul_comm (y : AE D), mul_assoc, Units.mul_inv_cancel_left, ← map_mul]
        congr 1
        field_simp
      rw [this]
      exact mul_mem (sum_mem fun i _ => mul_mem ((GlobalTheory.HeckeVal.inc_mem_iff D _).2 (hint _ ((hB _).1 (hb i)) β hβ)) (hw i)) ha
    rw [← one_mul a]
    refine Submodule.mul_induction_on (C := fun x => x * a ∈ 𝔞) h1 (fun x hx β hβ' => ?_) fun x y hx hy => ?_
    · rw [mul_assoc, mul_comm]
      exact 𝔞.smul_mem (⟨_, hβ β hβ'⟩ : 𝓞 D.host.E) hx
    · rw [add_mul]; exact add_mem hx hy
end GlobalTheory.TrueTheta
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TrueTheta
section Abstract
variable {E A : Type} [Field E] [NumberField E] [CommRing A] {S : Subring A} {ι : E →+* A} {N : ℕ}
  {g₁ g₂ : GL (Fin N) A} {L₁ L₂ : Submodule (𝓞 E) (Fin N → E)}
theorem maps_iff (hden : ∀ {κ : Type} [Fintype κ] (y : κ → A), ∃ m : ℕ, 0 < m ∧ ∀ i, (m : A) * y i ∈ S)
    (happ : ∀ (y : A) {m : ℕ}, 0 < m → ∃ b : E, ∃ s ∈ S, ι b = y + (m : A) * s)
    (m₁ : ∀ x, x ∈ L₁ ↔ ∀ i, (((g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A).mulVec fun j => ι (x j)) i ∈ S)
    (m₂ : ∀ x, x ∈ L₂ ↔ ∀ i, (((g₂⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A).mulVec fun j => ι (x j)) i ∈ S)
    (B : Matrix (Fin N) (Fin N) E) :
    (∀ v ∈ L₁, B.mulVec v ∈ L₂) ↔ ∀ i j, (((g₂⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) * B.map ι *
      (g₁ : Matrix (Fin N) (Fin N) A)) i j ∈ S := by
  have key : ∀ v : Fin N → E, (fun j => ι (B.mulVec v j)) = (B.map ι).mulVec fun j => ι (v j) :=
    fun v => funext fun j => RingHom.map_mulVec ι B v j
  have hmv : ∀ {M : Matrix (Fin N) (Fin N) A} {v : Fin N → A}, (∀ i j, M i j ∈ S) → (∀ i, v i ∈ S) →
      ∀ i, M.mulVec v i ∈ S := fun hM hv i => by
    simp only [Matrix.mulVec, dotProduct]
    exact sum_mem fun j _ => mul_mem (hM i j) (hv j)
  constructor
  · intro h i j
    set X := ((g₂⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) * B.map ι * (g₁ : Matrix (Fin N) (Fin N) A) with hX
    obtain ⟨m, hm, dm⟩ := hden (fun p : Fin N × Fin N => X p.1 p.2)
    obtain ⟨n, hn, dn⟩ := hden (fun p : Fin N × Fin N => ((g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) p.1 p.2)
    choose v s hs e using fun k => happ (((g₁ : Matrix (Fin N) (Fin N) A).mulVec (Pi.single j 1)) k) (Nat.mul_pos hm hn)
    have hw := hmv (M := (n : A) • ((g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A)) (fun i j => dn (i, j)) hs
    set w := ((n : A) • ((g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A)).mulVec s with hwd
    have ev : (fun k => ι (v k)) = (g₁ : Matrix (Fin N) (Fin N) A).mulVec (Pi.single j 1 + (m : A) • w) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hwd, Matrix.mulVec_mulVec, Matrix.mul_smul, Units.mul_inv,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      funext k
      simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
    have hv : v ∈ L₁ := (m₁ v).2 fun k => by
      rw [ev, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Pi.add_apply, Pi.single_apply]
      refine add_mem ?_ (mul_mem (natCast_mem _ _) (hw k))
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    have h1 := (m₂ _).1 (h v hv) i
    rw [key, ev, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hX, Matrix.mulVec_add, Matrix.mulVec_smul,
      ← Matrix.smul_mulVec, Matrix.mulVec_single_one, Pi.add_apply] at h1
    have := sub_mem h1 (hmv (M := (m : A) • X) (fun i j => dm (i, j)) hw i)
    rwa [add_sub_cancel_right] at this
  · intro h v hv
    rw [m₂]
    intro i
    have := hmv h ((m₁ v).1 hv) i
    rwa [Matrix.mulVec_mulVec, mul_assoc, Units.mul_inv, mul_one, ← Matrix.mulVec_mulVec, ← key] at this
end Abstract
end GlobalTheory.TrueTheta
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TrueTheta
section Abstract
variable {E A : Type} [Field E] [NumberField E] [CommRing A] {S : Subring A} {ι : E →+* A} {N : ℕ}
  {g₁ g₂ : GL (Fin N) A} {L₁ L₂ : Submodule (𝓞 E) (Fin N → E)}
theorem mem_det_iff (hden : ∀ {κ : Type} [Fintype κ] (y : κ → A), ∃ m : ℕ, 0 < m ∧ ∀ i, (m : A) * y i ∈ S)
    (happ : ∀ (y : A) {m : ℕ}, 0 < m → ∃ b : E, ∃ s ∈ S, ι b = y + (m : A) * s)
    (hint : ∀ e, ι e ∈ S ↔ IsIntegral ℤ e)
    (m₁ : ∀ x, x ∈ L₁ ↔ ∀ i, (((g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A).mulVec fun j => ι (x j)) i ∈ S)
    (m₂ : ∀ x, x ∈ L₂ ↔ ∀ i, (((g₂⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A).mulVec fun j => ι (x j)) i ∈ S)
    (a : E) : a ∈ Submodule.span (𝓞 E)
      {x | ∃ B : Matrix (Fin N) (Fin N) E, (∀ v ∈ L₁, B.mulVec v ∈ L₂) ∧ x = B.det} ↔
      (((Matrix.GeneralLinearGroup.det (g₁⁻¹ * g₂))⁻¹ : Aˣ) : A) * ι a ∈ S := by
  set J := Submodule.span (𝓞 E) {x | ∃ B : Matrix (Fin N) (Fin N) E, (∀ v ∈ L₁, B.mulVec v ∈ L₂) ∧ x = B.det} with hJ
  set u : Aˣ := Matrix.GeneralLinearGroup.det (g₁⁻¹ * g₂) with hu
  have hdet : ∀ B : Matrix (Fin N) (Fin N) E, ((u⁻¹ : Aˣ) : A) * ι B.det =
      (((g₂⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) * B.map ι *
        (g₁ : Matrix (Fin N) (Fin N) A)).det := by
    intro B
    rw [hu, ← map_inv, mul_inv_rev, inv_inv, Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]
    ring
  constructor
  · intro ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hA, rfl⟩ := hx
      rw [hdet]
      exact det_mem _ ((maps_iff hden happ m₁ m₂ B).1 hA)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, map_mul, mul_left_comm]
      exact mul_mem ((hint _).2 c.isIntegral_coe) hx
  · intro ha
    set G₁ : Matrix (Fin N) (Fin N) A := (g₁ : Matrix (Fin N) (Fin N) A) with hG₁
    set G₂ : Matrix (Fin N) (Fin N) A := ((g₂⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) with hG₂
    obtain ⟨n₁, hn₁, d₁⟩ := hden (fun p : Fin N × Fin N => G₁ p.1 p.2)
    obtain ⟨n₂, hn₂, d₂⟩ := hden (fun p : Fin N × Fin N => G₂ p.1 p.2)
    obtain ⟨k, hk, dk⟩ := hden (fun _ : Unit => (u : A))
    replace dk := dk ()
    have hsand : ∀ X : Matrix (Fin N) (Fin N) A, (∀ i j, X i j ∈ S) →
        ∀ i j, (G₂ * (((n₁ * n₂ : ℕ) : A) • X) * G₁) i j ∈ S := by
      intro X hX
      have : G₂ * (((n₁ * n₂ : ℕ) : A) • X) * G₁ = ((n₂ : A) • G₂) * X * ((n₁ : A) • G₁) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Nat.cast_mul]
      rw [this]
      exact mul_int _ (mul_int _ (fun i j => d₂ (i, j)) hX) fun i j => d₁ (i, j)
    have hn : 0 < n₁ * n₂ := Nat.mul_pos hn₁ hn₂
    generalize n₁ * n₂ = n at hsand hn
    have hnJ : ((n ^ N : ℕ) : E) ∈ J := by
      refine Submodule.subset_span ⟨(n : E) • 1, (maps_iff hden happ m₁ m₂ _).2 ?_, by simp⟩
      have : ((n : E) • (1 : Matrix (Fin N) (Fin N) E)).map ι = (n : A) • 1 := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      rw [this]
      refine hsand 1 fun i j => ?_
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    have hnN : 0 < n ^ N := pow_pos hn N
    generalize n ^ N = l at hnJ hnN
    have hm : 0 < l * k := Nat.mul_pos hnN hk
    choose b s hs e using fun i j => happ (((g₂ * g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) i j)
      (Nat.mul_pos hm hn)
    have eA : G₂ * (Matrix.of b).map ι * G₁ = 1 + ((l * k : ℕ) : A) • (G₂ * ((n : A) • Matrix.of s) * G₁) := by
      have : (Matrix.of b).map ι = ((g₂ * g₁⁻¹ : GL (Fin N) A) : Matrix (Fin N) (Fin N) A) +
          ((l * k : ℕ) : A) • (n : A) • Matrix.of s := by
        ext i j
        simp only [Matrix.map_apply, Matrix.of_apply, e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul,
          mul_assoc]
      rw [this, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hG₁, hG₂, ← Units.val_mul, ← Units.val_mul]
      simp
    have hX := hsand (Matrix.of s) hs
    have hAJ : (Matrix.of b).det ∈ J := by
      refine Submodule.subset_span ⟨_, (maps_iff hden happ m₁ m₂ _).2 fun i j => ?_, rfl⟩
      rw [eA, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
      refine add_mem ?_ (mul_mem (natCast_mem _ _) (hX i j))
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    obtain ⟨t, ht, et⟩ := det_one_add _ hX (l * k)
    rw [← eA, ← hdet] at et
    obtain ⟨r, w, hw, er⟩ := happ (((u⁻¹ : Aˣ) : A) * ι a) hm
    have hr' : ι r ∈ S := er ▸ add_mem ha (mul_mem (natCast_mem _ _) hw)
    have hr := (hint r).1 hr'
    have hc : IsIntegral ℤ ((l : E)⁻¹ * (a - r * (Matrix.of b).det)) := by
      rw [← hint]
      have := mul_mem dk (sub_mem (neg_mem hw) (mul_mem hr' ht))
      convert this using 1
      have h : ι (l : E)⁻¹ * (l : A) = 1 := by
        rw [← map_natCast ι, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hnN.ne'), map_one]
      have h' := u.mul_inv
      rw [map_mul, map_sub, map_mul]
      push_cast at et er
      generalize ((u⁻¹ : Aˣ) : A) = u' at *
      linear_combination (-ι (l : E)⁻¹ * u) * er - (ι (l : E)⁻¹ * u * ι r) * et +
        (k * u * (-w - ι r * t)) * h - ι (l : E)⁻¹ * (ι a - ι r * ι (Matrix.of b).det) * h'
    have := add_mem ((J).smul_mem (⟨_, hc⟩ : 𝓞 E) hnJ)
      ((J).smul_mem (⟨_, hr⟩ : 𝓞 E) hAJ)
    convert this using 1
    change a = (l : E)⁻¹ * (a - r * (Matrix.of b).det) * l + r * (Matrix.of b).det
    have : (l : E) ≠ 0 := Nat.cast_ne_zero.2 hnN.ne'
    field_simp
    ring
end Abstract
end GlobalTheory.TrueTheta
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TrueTheta
theorem mem_detId_iff : ∀ (D : D7) (N : ℕ) (g₁ g₂ : GL (Fin N) (AE D)) (L₁ L₂ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)), Moves D g₁ L₁ → Moves D g₂ L₂ → ∀ a, a ∈ detId D L₁ L₂ ↔ (((Matrix.GeneralLinearGroup.det (g₁⁻¹ * g₂))⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D :=
  fun D _ _ _ _ _ m₁ m₂ a => mem_det_iff (fin_denom D) (approx D) (GlobalTheory.HeckeVal.inc_mem_iff D) m₁ m₂ a
end GlobalTheory.TrueTheta
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TrueTheta
open GlobalTheory.NormSum.UnramHecke GlobalTheory.VacuumScalar
theorem exists_chi (D : D7) (κ : (AE D)ˣ →* ℂˣ) (h1 : ∀ u, IntU D u → κ u = 1)
    (h2 : ∀ z : D.host.Eˣ, (z : D.host.E) * D.host.conj z = 1 → ((κ (incU D z) : ℂˣ) : ℂ) = ∏ τ, (embT D τ z)⁻¹) :
    ∃ χ : IdE D → ℂ, IsChi D χ ∧ ∀ (n : ℕ) (g₁ g₂ : GA D n) L₁ L₂, Moves D (g₁ : GL (Fin n) (AE D)) L₁ →
      Moves D (g₂ : GL (Fin n) (AE D)) L₂ →
      χ (detId D L₁ L₂) = ((κ (Matrix.GeneralLinearGroup.det ((g₁⁻¹ * g₂ : GA D n) : GL (Fin n) (AE D))) : ℂˣ) : ℂ) := by
  obtain ⟨i1, i2, i3⟩ := idele_ideal_laws D
  let χ : IdE D → ℂ := fun 𝔞 =>
    if h : ∃ u : (AE D)ˣ, ∀ a, a ∈ 𝔞 ↔ ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D then ((κ h.choose : ℂˣ) : ℂ) else 0
  have hχ : ∀ (u : (AE D)ˣ) (𝔞 : IdE D), (∀ a, a ∈ 𝔞 ↔ ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D) →
      χ 𝔞 = ((κ u : ℂˣ) : ℂ) := by
    intro u 𝔞 hu
    have h : ∃ u : (AE D)ˣ, ∀ a, a ∈ 𝔞 ↔ ((u⁻¹ : (AE D)ˣ) : AE D) * inc D a ∈ OhE D := ⟨u, hu⟩
    have := h1 _ (i2 h.choose u fun a => (h.choose_spec a).symm.trans (hu a))
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    simp only [χ, dif_pos h, this]
  refine ⟨χ, ⟨fun 𝔞 𝔟 ha hb => ?_, fun z => ?_⟩, fun n g₁ g₂ L₁ L₂ m₁ m₂ => hχ _ _ (mem_detId_iff D n _ _ L₁ L₂ m₁ m₂)⟩
  · obtain ⟨u, hu⟩ := i3 𝔞 ha
    obtain ⟨v, hv⟩ := i3 𝔟 hb
    rw [hχ _ _ (i1 u v 𝔞 𝔟 hu hv), hχ _ _ hu, hχ _ _ hv, map_mul, Units.val_mul]
  · letI := D.host.cmStar
    have hz : (z : D.host.E) * D.host.conj z = 1 := by
      rw [← AdLattice.star_eq_conj]; exact z.2.2
    have hz0 : (z : D.host.E) ≠ 0 := left_ne_zero_of_mul_eq_one hz
    rw [hχ (incU D (Units.mk0 _ hz0)), h2 _ hz]
    · rfl
    intro a
    rw [← map_inv]
    change _ ↔ inc D (z : D.host.E)⁻¹ * inc D a ∈ OhE D
    rw [← map_mul, GlobalTheory.HeckeVal.inc_mem_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨b, rfl⟩
      rw [Algebra.smul_def, mul_comm, mul_inv_cancel_right₀ hz0]
      exact b.isIntegral_coe
    · intro h
      refine ⟨⟨_, h⟩, ?_⟩
      change (z : D.host.E)⁻¹ * a * z = a
      field_simp
end GlobalTheory.TrueTheta
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TrueTheta
theorem exists_coef_field : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ t0, GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0 → ∀ (N N' : ℕ), Even (N * N') → ∀ e0 : VC D N N' → ℂ, oddE0 D cc δ t0 N N' e0 → ∀ (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), SD D L → SD D L' → ∀ c ∈ Qbar, ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ CoefIn D (c • Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L L') e0) M := by
  intro D cc δ hC t0 ht N N' hev e0 he L L' hL hL' c hc
  have hG1 := (GlobalTheory.InducedType.induced_type D).1
  have s0 := GlobalTheory.VacuumScalar.sd_of_moves (GlobalTheory.VacuumScalar.moves_one D N)
  have s0' := GlobalTheory.VacuumScalar.sd_of_moves (GlobalTheory.VacuumScalar.moves_one D N')
  have k0 : KLat D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') := Or.inr ⟨_, _, s0, s0', rfl⟩
  have k1 : KLat D (tor0 D cc δ) (La D (tor0 D cc δ) L L') := Or.inr ⟨_, _, hL, hL', rfl⟩
  have huni := GlobalTheory.theta_translation_intertwiner_unitary D cc δ hC N N' _ _ k0 k1
  have hQ := (GlobalTheory.ThetaAlgebraic.taylor_algebraic D cc δ hC t0 ht N N' _ _ s0 s0' hev e0 he.2.2.2.1).2.2.2.1 L L' hL hL'
  have hD := ((GlobalTheory.CurveAlgebraic.integral_j_and_algebraic_data D hG1).2 cc δ hC).1
  have hTh := (huni e0 he.1).2.1
  change CoefIn D (Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L L') e0) Qbar at hQ
  have hne : Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L L') e0 ≠ 0 := fun h =>
    ne_zero_of_like hC ht s0 s0' he.2.2.2.1 (by rw [← (huni e0 he.1).2.2.2, h, GlobalTheory.VacuumScalar.Iop_zero])
  have hconj := fun ρ => GlobalTheory.ThetaConj.useConj_all D cc δ hC t0 ht N N' _ _ s0 s0' hev e0 he.2.2.2.1 Qbar ρ hD he.2.1
  set G := Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L L') e0 with hGdef
  obtain ⟨α₀, hα₀⟩ : ∃ α, TaylorLogMetric.taylor D G α ≠ 0 := by
    by_contra h
    push_neg at h
    refine hne (funext fun z => ?_)
    have := GlobalTheory.EntireTaylor.hasSum_taylor_mono D N N' G hTh.1 z
    simp only [h, zero_mul] at this
    exact this.unique hasSum_zero
  let φ : D.what₂.Tau → D.host.E →ₐ[ℚ] Qbar := fun τ =>
    RingHom.toRatAlgHom
      { toFun := fun x => ⟨embT D τ x, hD.1 τ x⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x y)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x y) }
  let bs := Module.finBasis ℚ D.host.E
  obtain ⟨M, hM, hfix⟩ := exists_field (Set.range (fun p : D.what₂.Tau × Fin _ => φ p.1 (bs p.2)) ∪
    {⟨_, hD.2.1⟩, ⟨_, hD.2.2⟩, ⟨c, hc⟩, ⟨_, hQ α₀⟩}) ((Set.finite_range _).union (Set.toFinite _))
  refine ⟨M, hM, fun α => ?_⟩
  have e1 : TaylorLogMetric.taylor D (c • G) α = c * TaylorLogMetric.taylor D G α := GlobalTheory.ThetaConj.taylor_mul D c hTh.1 α
  rw [e1]
  refine mul_mem (hfix ⟨c, hc⟩ fun σ h => h _ (by simp)) (hfix ⟨_, hQ α⟩ fun σ h => ?_)
  let ρ : Qbar →ₐ[ℚ] ℂ := Qbar.val.comp (σ : Qbar →ₐ[ℚ] Qbar)
  have hcj : ∀ (x : ℂ) (hx : x ∈ Qbar), cj Qbar ρ x = (σ ⟨x, hx⟩ : ℂ) := fun x hx => by
    rw [GlobalTheory.ThetaConj.cj_of_mem _ _ hx]; rfl
  have hlam : lamConj Qbar ρ (lamOf D cc δ) = lamOf D cc δ :=
    GlobalTheory.ThetaConj.lamConj_eq_self (GlobalTheory.CurveLattice.lattice_of_curve D hG1 cc δ hC).1
      ((hcj _ hD.2.1).trans (congrArg Subtype.val (h _ (by simp))))
      ((hcj _ hD.2.2).trans (congrArg Subtype.val (h _ (by simp))))
  have htor : torConj D (tor0 D cc δ) Qbar ρ = tor0 D cc δ := by
    have : (fun τ x => cj Qbar ρ (embT D τ x)) = fun τ x => embT D τ x := by
      funext τ x
      have e : ((σ : Qbar →ₐ[ℚ] Qbar).comp (φ τ)).toLinearMap = (φ τ).toLinearMap :=
        bs.ext fun i => h _ (Or.inl ⟨(τ, i), rfl⟩)
      exact (hcj _ (hD.1 τ x)).trans (congrArg Subtype.val (LinearMap.congr_fun e x))
    exact congrArg₂ Tor.mk this hlam
  obtain ⟨c1, c2, c3⟩ := hconj ρ
  obtain ⟨sg, hsg, c4⟩ := c3 L L' hL hL' hQ
  have c5 := c2 t0 (hlam.symm ▸ ht)
  rw [htor] at c1 c4 c5
  have u := huni _ c1
  have hsg0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> simp
  have hF : fnConj D Qbar ρ G ∈ ThSp D (tor0 D cc δ) (La D (tor0 D cc δ) L L') :=
    c4 ▸ GlobalTheory.InertSign.ThSp_smul sg u.2.1
  have hF0 : fnConj D Qbar ρ G ≠ 0 := by
    intro h0
    have h1 := (smul_eq_zero.1 (c4.symm.trans h0)).resolve_left hsg0
    refine ne_zero_of_like hC ht s0 s0' c5 ?_
    rw [← u.2.2.2]
    exact (congrArg _ h1).trans (GlobalTheory.VacuumScalar.Iop_zero _ _)
  obtain ⟨a, ha⟩ := (GlobalTheory.ThetaLine.theta_line D hG1 cc δ hC N N' _ k1).1 _ hF _ hTh hne
  have ht' := (GlobalTheory.ConjSeries.taylor_fnConj D N N' Qbar ρ G hF.1 hF0).1
  have e2 : ∀ β, (σ ⟨_, hQ β⟩ : ℂ) = a * TaylorLogMetric.taylor D G β := fun β => by
    rw [← hcj, ← ht', ha]
    exact GlobalTheory.ThetaConj.taylor_mul D a hTh.1 β
  have e3 := e2 α₀
  rw [h _ (by simp)] at e3
  have ha1 : a = 1 := mul_right_cancel₀ hα₀ (e3.symm.trans (one_mul _).symm)
  exact Subtype.ext (by rw [e2, ha1, one_mul])
end GlobalTheory.TrueTheta
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TrueTheta
open GlobalTheory.NormSum.UnramHecke GlobalTheory.VacuumScalar
theorem exists_family_of_curve : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∃ (χ : IdE D → ℂ) (e : FamE D), IsChi D χ ∧ vec22 D (tor0 D cc δ) e ∧ eq22 D (tor0 D cc δ) χ e := by
  intro D cc δ hc
  obtain ⟨t0, ht0⟩ := (GlobalTheory.TwoTorsionPt.exists_point D cc δ hc).1
  obtain ⟨κ, k1, k2, k3⟩ := exists_kappa D
  obtain ⟨χ, hχ, hdet⟩ := exists_chi D κ k1 k2
  have hv : ∀ N N' : ℕ, ∃ e0 : VC D N N' → ℂ, Even (N * N') → oddE0 D cc δ t0 N N' e0 ∧ e0 ≠ 0 := by
    intro N N'
    by_cases h : Even (N * N')
    · obtain ⟨e0, he⟩ := GlobalTheory.Vacuum.exists_vacuum D cc δ hc t0 ht0 N N' h
      exact ⟨e0, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose e0 he0 using hv
  let e : FamE D := fun N N' L L' =>
    (χ (detId D (stdL D N) L) ^ ((N' / 2 : ℕ) : ℤ) * χ (detId D (stdL D N') L') ^ (-((N / 2 : ℕ) : ℤ))) •
      Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L L') (e0 N N')
  have hsc : ∀ {N N' : ℕ} (g : GA D N) (g' : GA D N') L L', Moves D (g : GL (Fin N) (AE D)) L →
      Moves D (g' : GL (Fin N') (AE D)) L' → e N N' L L' = ((scal κ g g' : ℂˣ) : ℂ) •
        Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L L') (e0 N N') := by
    intro N N' g g' L L' hL hL'
    simp only [e]
    rw [hdet N 1 g _ _ (moves_one D N) hL, hdet N' 1 g' _ _ (moves_one D N') hL', inv_one, inv_one, one_mul, one_mul,
      scal, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  have hW : ∀ N N', Even N → Even N' → ∃ W : WeilO D cc δ N N' (e0 N N'),
      (∀ τ, 2 * (0 : ℤ) = W.ep * W.chV.n τ + (N : ℤ)) ∧ (∀ τ, 2 * (0 : ℤ) = W.ep' * W.chV'.n τ - (N' : ℤ)) ∧
      ∀ (g : GA D N) (g' : GA D N') L L', Moves D (g : GL (Fin N) (AE D)) L → Moves D (g' : GL (Fin N') (AE D)) L' →
        ((scal κ g g' : ℂˣ) : ℂ) ∈ Qbar ∧ W.Om g g' (e0 N N') = e N N' L L' := by
    intro N N' hN hN'
    obtain ⟨a, b⟩ := he0 N N' (hN.mul_right _)
    obtain ⟨W, w1, w2, w3⟩ := k3 cc δ hc N N' hN hN' _ a.1 b
    exact ⟨W, w1, w2, fun g g' L L' hL hL' =>
      ⟨(w3 g g' L L' hL hL').1, by rw [(w3 g g' L L' hL hL').2, hsc g g' L L' hL hL']⟩⟩
  have hTT := fun N N' => (GlobalTheory.ThetaLevels.levels_closed D cc δ hc N N').1
  have hmove : ∀ N N', Even N → Even N' → ∀ (g h : GA D N) (g' h' : GA D N') L L₁ L' L₁',
      Moves D (g : GL (Fin N) (AE D)) L → Moves D (h : GL (Fin N) (AE D)) L₁ →
      Moves D (g' : GL (Fin N') (AE D)) L' → Moves D (h' : GL (Fin N') (AE D)) L₁' →
      e N N' L₁ L₁' = ((scal κ (g⁻¹ * h) (g'⁻¹ * h') : ℂˣ) : ℂ) •
        Iop D (tor0 D cc δ) (La D (tor0 D cc δ) L L') (La D (tor0 D cc δ) L₁ L₁') (e N N' L L') := by
    intro N N' hN hN' g h g' h' L L₁ L' L₁' m1 m2 m3 m4
    obtain ⟨W, -, -, w⟩ := hW N N' hN hN'
    obtain ⟨a, b⟩ := he0 N N' (hN.mul_right _)
    obtain ⟨M, hM⟩ := exists_moves (g⁻¹ * h)
    obtain ⟨M', hM'⟩ := exists_moves (g'⁻¹ * h')
    have s0 := sd_of_moves (moves_one D N)
    have s0' := sd_of_moves (moves_one D N')
    have hI := (GlobalTheory.theta_translation_intertwiner_unitary D cc δ hc N N' _ _ (Or.inr ⟨_, _, s0, s0', rfl⟩)
      (Or.inr ⟨_, _, sd_of_moves hM, sd_of_moves hM', rfl⟩) _ a.1).2.1
    have hio := GlobalTheory.WeilInter.om_iop D cc δ hc (GlobalTheory.InertSign.delta_ne_zero hc) N N' _ W g 1 (g⁻¹ * h) g' 1 (g'⁻¹ * h')
      _ L M L₁ _ L' M' L₁' (moves_one D N) (moves_one D N') (by rwa [mul_one]) (by rwa [mul_one]) hM hM'
      (by rwa [mul_inv_cancel_left]) (by rwa [mul_inv_cancel_left]) _ a.1
    rw [← (w h h' _ _ m2 m4).2, ← (w g g' _ _ m1 m3).2, ← hio]
    conv_lhs => rw [← mul_inv_cancel_left g h, ← mul_inv_cancel_left g' h', W.mul _ _ _ _ _ (hTT N N' _ _ s0 s0' _ a.1),
      (w _ _ _ _ hM hM').2, hsc _ _ _ _ hM hM']
    exact W.smul _ _ _ _ (hTT N N' _ _ (sd_of_moves hM) (sd_of_moves hM') _ hI)
  refine ⟨χ, e, hχ, fun N N' L L' ⟨hN, hN', hL, hL'⟩ => ?_, fun N N' L L' hN hN' γ γ' => ?_,
    fun N N' L L' L'' hN hN' => ?_, fun N N' L L₁ L' hN hN' => ?_⟩
  · obtain ⟨g, hg⟩ := exists_moves_of_selfDual D N L hL
    obtain ⟨g', hg'⟩ := exists_moves_of_selfDual D N' L' hL'
    obtain ⟨W, -, -, w⟩ := hW N N' hN hN'
    obtain ⟨a, b⟩ := he0 N N' (hN.mul_right _)
    have hI := (GlobalTheory.theta_translation_intertwiner_unitary D cc δ hc N N' _ _
      (Or.inr ⟨_, _, sd_of_moves (moves_one D N), sd_of_moves (moves_one D N'), rfl⟩)
      (Or.inr ⟨_, _, hL, hL', rfl⟩) _ a.1).2.1
    change e N N' L L' ∈ Th D (tor0 D cc δ) L L' ∧ e N N' L L' ≠ 0 ∧ ∃ M : IntermediateField ℚ ℂ,
      FiniteDimensional ℚ M ∧ CoefIn D (e N N' L L') M
    rw [hsc g g' L L' hg hg']
    exact ⟨GlobalTheory.InertSign.ThSp_smul _ hI, smul_ne_zero (Units.ne_zero _) (lattice_facts hc a.1 b hg hg').1,
      exists_coef_field D cc δ hc t0 ht0 N N' (hN.mul_right _) _ a L L' hL hL' _ (w g g' L L' hg hg').1⟩
  · obtain ⟨g, hg⟩ := exists_moves_of_selfDual D N L.1 L.2
    obtain ⟨g', hg'⟩ := exists_moves_of_selfDual D N' L'.1 L'.2
    obtain ⟨γA, hγ⟩ := exists_rat γ
    obtain ⟨γA', hγ'⟩ := exists_rat γ'
    obtain ⟨W, w1, w2, w⟩ := hW N N' hN hN'
    obtain ⟨a, b⟩ := he0 N N' (hN.mul_right _)
    have hT := hTT N N' _ _ (sd_of_moves (moves_one D N)) (sd_of_moves (moves_one D N')) _ a.1
    have := GlobalTheory.RatEqui.oddEq_of_even D cc δ hc t0 ht0 N N' hN hN' _ a W γA γA' _ _ (fun _ => 0) (fun _ => 0) hγ hγ' w1 w2
      _ (W.maps g g' _ hT)
    change pull D (tor0 D cc δ) _ _ (e N N' _ _) = e N N' _ _
    rw [← (w _ _ _ _ (moves_smulLat hγ hg) (moves_smulLat hγ' hg')).2, W.mul _ _ _ _ _ hT, this, (w _ _ _ _ hg hg').2]
    funext z
    simp
  · obtain ⟨g, hg⟩ := exists_moves_of_selfDual D N L.1 L.2
    obtain ⟨g', hg'⟩ := exists_moves_of_selfDual D N' L'.1 L'.2
    obtain ⟨h', hh'⟩ := exists_moves_of_selfDual D N' L''.1 L''.2
    change e N N' _ _ = fun z => χ _ ^ _ * Iop D (tor0 D cc δ) _ _ (e N N' _ _) z
    rw [hmove N N' hN hN' g g g' h' _ _ _ _ hg hg hg' hh', hdet _ _ _ _ _ hg' hh', scal, inv_mul_cancel g]
    funext z
    simp
  · obtain ⟨g, hg⟩ := exists_moves_of_selfDual D N L.1 L.2
    obtain ⟨g', hg'⟩ := exists_moves_of_selfDual D N' L'.1 L'.2
    obtain ⟨h, hh⟩ := exists_moves_of_selfDual D N L₁.1 L₁.2
    change e N N' _ _ = fun z => χ _ ^ _ * Iop D (tor0 D cc δ) _ _ (e N N' _ _) z
    rw [hmove N N' hN hN' g h g' g' _ _ _ _ hg hh hg' hg', hdet _ _ _ _ _ hg hh, scal, inv_mul_cancel g']
    funext z
    simp
end GlobalTheory.TrueTheta
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_thetaVectorFamily_of_curveDatum : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∃ (χ : IdE D → ℂ) (e : FamE D), IsChi D χ ∧ vec22 D (tor0 D cc δ) e ∧ eq22 D (tor0 D cc δ) χ e := by
  first | exact @GlobalTheory.TrueTheta.exists_family_of_curve | exact GlobalTheory.TrueTheta.exists_family_of_curve | (intros; apply GlobalTheory.TrueTheta.exists_family_of_curve <;> assumption)
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaMove.Moved
namespace GlobalTheory.Mem.NatEqui
variable {D : D7}
theorem eqP : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : IdE D → ℂ),
    IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → IsChi D χ → B.EqP χ := by
  intro D cc δ B χ hc hδ hχ
  letI := D.host.cmStar
  have hC : Crv D cc δ := ⟨hc, hδ⟩
  obtain ⟨χ', e, hχ', hv, q1, q2, q3⟩ := GlobalTheory.T.exists_thetaVectorFamily_of_curveDatum D cc δ hC
  have key : ∀ N N', Even N → Even N' → ∃ a : ℂ, ∀ L L', SD D L → SD D L' → B.eNat χ N N' L L' =
      fun z => (a * (Base.chiFac χ N N' L L' / Base.chiFac χ' N N' L L')) * e N N' L L' z := by
    intro N N' hN hN'
    have s := sd_stdL D N
    have s' := sd_stdL D N'
    obtain ⟨v1, v2, -⟩ := hv N N' _ _ ⟨hN, hN', s, s'⟩
    obtain ⟨a, ha⟩ := (GlobalTheory.ThetaLine.theta_line D (GlobalTheory.InducedType.induced_type D).1 cc δ hC N N' _
      (Or.inr ⟨_, _, s, s', rfl⟩)).1 _
      (GlobalTheory.Mem.Col2.WeilVac.thZero_mem B (GlobalTheory.FourthRootStd.stdOK_of_crv D cc δ B hC) N N') _ v1 v2
    refine ⟨a, fun L L' h h' => funext fun z => ?_⟩
    have e3 := q3 N N' ⟨_, s⟩ ⟨L, h⟩ ⟨_, s'⟩ hN hN'
    have e2 := congrFun (q2 N N' ⟨L, h⟩ ⟨_, s'⟩ ⟨L', h'⟩ hN hN') z
    dsimp only at e2 e3
    rw [e3, iop_mul, ← mul_assoc, mul_comm (χ' _ ^ _)] at e2
    have hh : B.thHalf N N' L = fun w => a * Iop D (tor0 D cc δ) (La D (tor0 D cc δ) (stdL D N) (stdL D N'))
        (La D (tor0 D cc δ) L (stdL D N')) (e N N' (stdL D N) (stdL D N')) w := by
      funext w
      rw [Base.thHalf, ha]
      exact iop_mul D _ _ _ a _ w
    have h0 := chiFac_ne_zero hχ' h h'
    change Base.chiFac χ N N' L L' * B.thMoved N N' L L' z = _
    rw [Base.thMoved, hh, iop_mul, e2]
    change _ = a * (_ / Base.chiFac χ' N N' L L') * (Base.chiFac χ' N N' L L' * _)
    field_simp
  refine ⟨fun N N' L L' hN hN' γ γ' => ?_, fun N N' L L' L'' hN hN' => ?_, fun N N' L L₁ L' hN hN' => ?_⟩
  · obtain ⟨a, ha⟩ := key N N' hN hN'
    rw [ha _ _ L.2 L'.2, ha _ _ (sd_smulLat L.2 γ) (sd_smulLat L'.2 γ'), ← q1 N N' L L' hN hN' γ γ']
    have h1 := chiFac_ne_zero hχ' (sd_smulLat L.2 γ) (sd_smulLat L'.2 γ')
    have h0 := chiFac_ne_zero hχ' L.2 L'.2
    funext z
    change _ * pull D _ _ _ (e N N' L.1 L'.1) z = _
    congr 2
    rw [div_eq_div_iff h0 h1]
    unfold Base.chiFac
    rw [chi_smulLat hχ L.2, chi_smulLat hχ L'.2, chi_smulLat hχ' L.2, chi_smulLat hχ' L'.2]
    simp only [mul_zpow]
    ring
  · obtain ⟨a, ha⟩ := key N N' hN hN'
    rw [ha _ _ L.2 L'.2, ha _ _ L.2 L''.2, q2 N N' L L' L'' hN hN']
    funext z
    have h1 := zpow_ne_zero (-((N / 2 : ℕ) : ℤ)) (chi_detId_ne_zero hχ' L'.2 L''.2)
    rw [iop_mul, chiFac_right hχ _ L'.2 L''.2, chiFac_right hχ' _ L'.2 L''.2]
    have h0 := chiFac_ne_zero hχ' L.2 L'.2
    generalize χ' _ ^ _ = u at h1 ⊢
    field_simp
  · obtain ⟨a, ha⟩ := key N N' hN hN'
    rw [ha _ _ L.2 L'.2, ha _ _ L₁.2 L'.2, q3 N N' L L₁ L' hN hN']
    funext z
    have h1 := zpow_ne_zero (((N' / 2 : ℕ) : ℤ)) (chi_detId_ne_zero hχ' L.2 L₁.2)
    rw [iop_mul, chiFac_left hχ _ L.2 L₁.2, chiFac_left hχ' _ L.2 L₁.2]
    have h0 := chiFac_ne_zero hχ' L.2 L'.2
    generalize χ' _ ^ _ = u at h1 ⊢
    field_simp
end GlobalTheory.Mem.NatEqui
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H NumberField IsDedekindDomain Classical
open GlobalTheory.MomT GlobalTheory.MomT.CocInt GlobalTheory.ThetaMove
noncomputable section
namespace GlobalTheory.KerLaw
open GlobalTheory.ThetaMove.SeamMoves
theorem thC_left_stab : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ), s.Ok → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → TaylorLogMetric.IsChi D χ → ∀ (a b : ℕ) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)), TaylorLogMetric.admitted D a b (s.lat N) (s.lat N') → ∀ (SS : Finset (HeightOneSpectrum (𝓞 X.E))) (c : ℕ) (Ξ : HomE X.E a b → ℂ), 0 < c → (∀ P ∈ SS, conjPrime₂ P ∉ SS) → (∀ P ∈ SS, ((D.host.QS : ℕ) : 𝓞 X.E) ∉ P.asIdeal ∧ ((D.host.q : ℕ) : 𝓞 X.E) ∉ P.asIdeal) → (∀ x, ∀ z ∈ mulLat c (homAt SS N N'), Ξ (x + z) = Ξ x) → ∀ (γ : UF X.E b), gmap γ.1 N' = N' → ∀ k : ℂ, (∀ x, Ξ (γ.1.toLinearMap ∘ₗ x) = k * Ξ x) → ∀ z : VCx X.Tau a b, thC (X.embC (ambOf s B χ cD : Amb X).σ₀) (ambOf s B χ cD : Amb X).δ (ambOf s B χ cD : Amb X).d (ambOf s B χ cD : Amb X).sc (ambOf s B χ cD : Amb X).AA SS N N' c Ξ ((ambOf s B χ cD : Amb X).e a b N N') (fun τ => (((LinearMap.toMatrix' γ.1.toLinearMap).map (X.embC (ambOf s B χ cD : Amb X).σ₀ τ)) * Matrix.of (z τ) : Matrix _ _ ℂ)) = k * thC (X.embC (ambOf s B χ cD : Amb X).σ₀) (ambOf s B χ cD : Amb X).δ (ambOf s B χ cD : Amb X).d (ambOf s B χ cD : Amb X).sc (ambOf s B χ cD : Amb X).AA SS N N' c Ξ ((ambOf s B χ cD : Amb X).e a b N N') z := by
  intro D X s cc δ B χ cD hok hcc hδ hχ a b N N' hA SS c Ξ hc hSS h2q hΞ γ hγ k hk z
  have hC : StandardLatticesGL3.Crv D cc δ := ⟨hcc, hδ⟩
  have hT : Nonempty X.Tau := (⟨D.eTau.symm (Classical.arbitrary _)⟩ : Nonempty D.what₂.Tau).map s.iT.symm
  have hK : StandardLatticesGL3.KLat D (TaylorLogMetric.tor0 D cc δ) (TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) (s.lat N) (s.lat N')) :=
    Or.inr ⟨_, _, hA.2.2.1, hA.2.2.2, rfl⟩
  obtain ⟨f1, -, f3, f4⟩ := GlobalTheory.ThetaInter.klat_facts hC hK
  have hq := (GlobalTheory.ThetaLine.theta_line D (GlobalTheory.InducedType.induced_type D).1 cc δ hC a b _ hK).2.2.2.2.2.2
  have hlam := (GlobalTheory.PeriodTransport.seam_lattices X D s cc δ B χ cD hok).2 a b N N'
  obtain ⟨-, h2, h3⟩ := (Transport.inter_transport _ _ (reidx s a b) (Formalism.L2.Ker.HV (ambOf s B χ cD).sc)
    (formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau a b) (alV (ambOf s B χ cD).d (ambOf s B χ cD).sc) (TaylorLogMetric.al D B.tor)
    (lam (ambOf s B χ cD) N N') (lam (ambOf s B χ cD) N N') (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N'))
    (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N')) 0 (form_reidx s _ a b) hlam hlam
    (fun x hx => by
      obtain ⟨m, hm⟩ := hq (reidx s a b x) ((hlam x).1 hx)
      exact alV_eq s B x hm)
    (isHerm_formV _ _ _ _) f3 f4).1
  have hfg : (lam (ambOf s B χ cD) N N').FG := by
    have e : lam (ambOf s B χ cD) N N' =
        (TaylorLogMetric.La D B.tor (s.lat N) (s.lat N')).map (reidx s a b).symm.toLinearMap.toAddMonoidHom := by
      ext x
      rw [hlam]
      refine ⟨fun h => ⟨_, h, (reidx s a b).symm_apply_apply x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      change reidx s a b ((reidx s a b).symm y) ∈ _
      rwa [LinearEquiv.apply_symm_apply]
    rw [e]
    obtain ⟨S, hS⟩ := f1
    exact ⟨S.image _, by rw [Finset.coe_image, ← AddMonoidHom.map_closure, hS]⟩
  exact core (ambOf s B χ cD) (fun τ x => by
      change s.σ₀ (X.emb τ (star x)) = starRingEnd ℂ (s.σ₀ (X.emb τ x))
      rw [hok.1, hok.1, hok.2, GlobalTheory.InertSign.embT_conj]) (delta_ne_zero B) hc hSS
    (fun P hP => aa_le s B χ cD (h2q P hP).1 (h2q P hP).2) h2 hfg (h3 _ (eNat_mem B χ hC hA.2.2.1 hA.2.2.2)) hΞ γ hγ
    (vac_leftE s B χ cD hok (GlobalTheory.Mem.NatEqui.eqP D cc δ B χ hcc hδ hχ) hA γ hγ) hk z
end GlobalTheory.KerLaw
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section RedLemmas
variable {E : Type} [Field E] [NumberField E]
end RedLemmas
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.HermitianLatticesTheory
section Glue
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Glue
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.Host
namespace GlobalTheory.MuConj
theorem g_notMem {X : Fields} {Pr : Primes X} (h : Pr.Ok) (P : HeightOneSpectrum (𝓞 X.E)) (h1 : P ∉ Pr.vGs)
    (h2 : conjPrime₂ P ∉ Pr.vGs) (i : Fin 2) : ((Pr.g i : ℕ) : 𝓞 X.E) ∉ P.asIdeal := by
  classical
  intro hm
  have hg : ((Pr.g i : ℕ) : 𝓞 X.E) ≠ 0 := Nat.cast_ne_zero.2 (h.g_prime i).ne_zero
  rw [← h.piG_norm i] at hm hg
  have hsub : ∀ Q, Q ∈ Pr.vG i → Q ∈ Pr.vGs := by
    intro Q hQ
    unfold Primes.vGs
    rw [Finset.mem_union]
    fin_cases i
    · exact Or.inl hQ
    · exact Or.inr hQ
  have hne : X.conjO (Pr.piG i) ≠ 0 := right_ne_zero_of_mul hg
  rcases P.isPrime.mem_or_mem hm with h3 | h3
  · refine h2 (hsub _ (mem_divs_of_mem hne ?_))
    show cO X.E (cO X.E (Pr.piG i)) ∈ P.asIdeal
    rw [cO_cO]
    exact h3
  · exact h1 (hsub _ (mem_divs_of_mem hne h3))
end GlobalTheory.MuConj
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Local
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {F : Type} [Field F] [NumberField F] [Algebra F E]
open Classical
theorem place_prod (hF : ∀ x : F, star (algebraMap F E x) = algebraMap F E x) (hr : Module.finrank F E = 2)
    (hc : ∃ a : E, star a ≠ a) (hu : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal.ramificationIdxIn (𝓞 E) = 1)
    {χ : HChar E} (hχ : χ.TrivOn F) (ht : ∀ P, χ.TameAt P) {T : Finset (HeightOneSpectrum (𝓞 E))}
    (hT : ∀ P ∈ T, conjPrime₂ P ∉ T) (hun : ∀ P, P ∉ T → conjPrime₂ P ∉ T → χ.UnrAt P) {x z : Eˣ} (hxz : (x : E) = z * star (x : E))
    (hz : ∀ P : HeightOneSpectrum (𝓞 E), P.valuation E (z : E) = 1) (v : HeightOneSpectrum (𝓞 F)) :
    ∏ P ∈ aboveF (L := E) F v, χ.locK P x = ∏ P ∈ T with P.under (𝓞 F) = v, χ.locK P z := by
  classical
  have hvc : ∀ (W : HeightOneSpectrum (𝓞 E)) (t : E), (conjPrime₂ W).valuation E t = W.valuation E (star t) :=
    fun W t => valuation_conjP W t
  have hcc : ∀ W : HeightOneSpectrum (𝓞 E), conjPrime₂ (conjPrime₂ W) = W := fun W => conjP_conjP' W
  have hund : ∀ W : HeightOneSpectrum (𝓞 E), (conjPrime₂ W).under (𝓞 F) = W.under (𝓞 F) :=
    fun W => (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W (conjPrime₂ W)).mpr (Or.inr rfl)
  have habv : ∀ W : HeightOneSpectrum (𝓞 E), aboveF (L := E) F (W.under (𝓞 F)) = {W, conjPrime₂ W} := by
    intro W; ext R
    simp only [aboveF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton]
    exact under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R
  have hxstar : ∀ W : HeightOneSpectrum (𝓞 E), (conjPrime₂ W).valuation E (x : E) = W.valuation E (x : E) := by
    intro W
    rw [hvc]
    conv_rhs => rw [hxz, map_mul, hz W, one_mul]

  have Hsh : ∀ W : HeightOneSpectrum (𝓞 E), ∃ pu : Eˣ, ∃ m : ℤ,
      W.valuation E ((x * pu ^ m : Eˣ) : E) = 1 ∧ (conjPrime₂ W).valuation E ((x * pu ^ m : Eˣ) : E) = 1 ∧
      ((x * pu ^ m : Eˣ) : E) = z * star ((x * pu ^ m : Eˣ) : E) ∧
      ∏ R ∈ ({W, conjPrime₂ W} : Finset (HeightOneSpectrum (𝓞 E))), χ.locK R pu = 1 := by
    intro W
    obtain ⟨π, hπ⟩ := (W.under (𝓞 F)).valuation_exists_uniformizer F
    have hπ0 : π ≠ 0 := by
      rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
    have hp0 : algebraMap F E π ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap F E).injective]; exact hπ0
    obtain ⟨pu, hpu⟩ : ∃ pu : Eˣ, (pu : E) = algebraMap F E π := ⟨Units.mk0 _ hp0, rfl⟩
    have hpQ : W.valuation E (algebraMap F E π) = WithZero.exp (-1 : ℤ) := by
      rw [valuation_up hr hu]; exact hπ
    have hpQ' : (conjPrime₂ W).valuation E (algebraMap F E π) = WithZero.exp (-1 : ℤ) := by
      rw [valuation_up hr hu, hund]; exact hπ
    have hx0 : W.valuation E (x : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
    obtain ⟨m, hm⟩ : ∃ m : ℤ, W.valuation E (x : E) = WithZero.exp m := ⟨_, (WithZero.exp_log hx0).symm⟩
    have hcalc : WithZero.exp m * WithZero.exp (-1 : ℤ) ^ m = 1 := by
      rw [← WithZero.exp_zsmul, ← WithZero.exp_add, smul_eq_mul, mul_neg_one, add_neg_cancel, WithZero.exp_zero]
    refine ⟨pu, m, ?_, ?_, ?_, ?_⟩
    · rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hpu, hpQ, hm]; exact hcalc
    · rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hpu, hpQ', hxstar, hm]; exact hcalc
    · rw [Units.val_mul, Units.val_zpow_eq_zpow_val, hpu, star_mul, star_zpow₀, hF]
      conv_lhs => rw [hxz]
      ring
    · have htriv : (∏ R ∈ aboveF (L := E) F (W.under (𝓞 F)), (χ.locK R).comp (upF F)) (Units.mk0 π hπ0) = 1 :=
        hχ.1 (W.under (𝓞 F)) (Units.mk0 π hπ0)
      have hup : upF F (Units.mk0 π hπ0) = pu := by
        ext; simp [upF, hpu]
      rw [MonoidHom.finsetProd_apply, habv W] at htriv
      simpa only [MonoidHom.comp_apply, hup] using htriv
  have Hcore : ∀ W : HeightOneSpectrum (𝓞 E), W ≠ conjPrime₂ W → χ.locK W x * χ.locK (conjPrime₂ W) x = χ.locK W z := by
    intro W hQ
    obtain ⟨pu, m, h1, h2, h3, h4⟩ := Hsh W
    have hs := split_prod hF hr ‹∃ a : E, star a ≠ a› hχ ht hQ h3 h1 h2
    rw [Finset.prod_pair hQ] at h4
    rw [map_mul, map_mul, map_zpow, map_zpow, mul_mul_mul_comm, ← mul_zpow, h4, one_zpow, mul_one] at hs
    exact hs
  by_cases hv : ∃ W : HeightOneSpectrum (𝓞 E), W.under (𝓞 F) = v
  swap
  · push Not at hv
    have h1 : aboveF (L := E) F v = ∅ := by
      ext R
      simp only [aboveF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
      exact hv R
    rw [h1, Finset.prod_empty, Finset.filter_false_of_mem (fun R _ => hv R), Finset.prod_empty]
  obtain ⟨W, rfl⟩ := hv
  rw [habv W]
  by_cases hQ : W = conjPrime₂ W
  · have hQT : W ∉ T := fun h => hT W h (hQ ▸ h)
    rw [Finset.filter_false_of_mem (fun R hR hRu => by
      rcases (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R).mp hRu with rfl | rfl
      · exact hQT hR
      · exact hQT (hQ ▸ hR)), Finset.prod_empty]
    rw [← hQ, Finset.insert_eq_of_mem (Finset.mem_singleton_self W), Finset.prod_singleton]
    obtain ⟨pu, m, h1, -, -, h4⟩ := Hsh W
    rw [← hQ, Finset.insert_eq_of_mem (Finset.mem_singleton_self W), Finset.prod_singleton] at h4
    have hunr : χ.UnrAt W := hun W hQT (hQ ▸ hQT)
    have hx1 := locK_unr hunr h1
    rw [map_mul, map_zpow, h4, one_zpow, mul_one] at hx1
    exact hx1
  · rw [Finset.prod_pair hQ]
    by_cases hQT : W ∈ T
    · have hf : T.filter (fun R => R.under (𝓞 F) = W.under (𝓞 F)) = {W} := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hR, hRu⟩
          rcases (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R).mp hRu with rfl | rfl
          · rfl
          · exact absurd hR (hT W hQT)
        · rintro rfl; exact ⟨hQT, rfl⟩
      rw [hf, Finset.prod_singleton]
      exact Hcore W hQ
    by_cases hQT' : conjPrime₂ W ∈ T
    · have hf : T.filter (fun R => R.under (𝓞 F) = W.under (𝓞 F)) = {conjPrime₂ W} := by
        ext R
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hR, hRu⟩
          rcases (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R).mp hRu with rfl | rfl
          · exact absurd hR hQT
          · rfl
        · rintro rfl; exact ⟨hQT', hund W⟩
      rw [hf, Finset.prod_singleton, mul_comm]
      have hne : conjPrime₂ W ≠ conjPrime₂ (conjPrime₂ W) := by
        rw [hcc]; exact fun h => hQ h.symm
      have := Hcore (conjPrime₂ W) hne
      rw [hcc] at this
      exact this
    · rw [Finset.filter_false_of_mem (fun R hR hRu => by
        rcases (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W R).mp hRu with rfl | rfl
        · exact hQT hR
        · exact hQT' hR), Finset.prod_empty, Hcore W hQ]
      exact locK_unr (hun W hQT hQT') (hz W)
end Local
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Local
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {F : Type} [Field F] [NumberField F] [Algebra F E]
theorem inf_mul_prod (hF : ∀ x : F, star (algebraMap F E x) = algebraMap F E x) (hr : Module.finrank F E = 2)
    (hc : ∃ a : E, star a ≠ a) (hu : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal.ramificationIdxIn (𝓞 E) = 1)
    {χ : HChar E} (hχ : χ.TrivOn F) (ht : ∀ P, χ.TameAt P) {T : Finset (HeightOneSpectrum (𝓞 E))}
    (hT : ∀ P ∈ T, conjPrime₂ P ∉ T) (hun : ∀ P, P ∉ T → conjPrime₂ P ∉ T → χ.UnrAt P) {x z : Eˣ} (hxz : (x : E) = z * star (x : E))
    (hz : ∀ P : HeightOneSpectrum (𝓞 E), P.valuation E (z : E) = 1) :
    χ.inf x * ∏ P ∈ T, χ.locK P z = 1 := by
  classical
  have hund : ∀ W : HeightOneSpectrum (𝓞 E), (conjPrime₂ W).under (𝓞 F) = W.under (𝓞 F) :=
    fun W => (under_eq_iff hF hr ‹∃ a : E, star a ≠ a› W (conjPrime₂ W)).mpr (Or.inr rfl)
  have hmem : ∀ (w : HeightOneSpectrum (𝓞 F)) (U : HeightOneSpectrum (𝓞 E)),
      U ∈ aboveF (L := E) F w ↔ U.under (𝓞 F) = w := by
    intro w U; simp only [aboveF, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  obtain ⟨V, hV⟩ : ∃ V : Finset (HeightOneSpectrum (𝓞 F)),
      V = (T ∪ (GlobalTheory.HeckeProduct.finite_ordF x).toFinset).image (fun U => U.under (𝓞 F)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 E)), S = V.biUnion (fun w => aboveF (L := E) F w) :=
    ⟨_, rfl⟩
  have hmemS : ∀ U, U ∈ S ↔ U.under (𝓞 F) ∈ V := by
    intro U; rw [hS, Finset.mem_biUnion]; constructor
    · rintro ⟨w, hw, hU⟩; rw [hmem] at hU; rw [hU]; exact hw
    · intro h; exact ⟨_, h, (hmem _ _).mpr rfl⟩
  have hTV : ∀ U ∈ T, U.under (𝓞 F) ∈ V := fun U hU => by
    rw [hV]; exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ hU)
  have hunr : ∀ U, U ∉ S → χ.UnrAt U := by
    intro U hU
    rw [hmemS] at hU
    apply hun U
    · exact fun h => hU (hTV U h)
    · intro h; apply hU; rw [← hund U]; exact hTV _ h
  have hord : ∀ U, U ∉ S → ordF U x = 0 := by
    intro U hU
    by_contra h
    rw [hmemS, hV] at hU
    exact hU (Finset.mem_image_of_mem _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h)))
  have hPR := GlobalTheory.HeckeProduct.productRule χ S hunr x
  have hfin : (∏ᶠ (U : HeightOneSpectrum (𝓞 E)) (_ : U ∉ S), χ.val U ^ ordF U x) = 1 := by
    apply finprod_eq_one_of_forall_eq_one
    intro U
    rw [finprod_eq_if]
    split_ifs with hU
    · rfl
    · rw [hord U hU, zpow_zero]
  have hprod : ∏ U ∈ S, χ.locK U x = ∏ U ∈ T, χ.locK U z := by
    rw [hS, Finset.prod_biUnion]
    · rw [← Finset.prod_fiberwise_of_maps_to hTV]
      apply Finset.prod_congr rfl
      intro w _
      exact place_prod hF hr ‹∃ a : E, star a ≠ a› hu hχ ht hT hun hxz hz w
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro U h₁ h₂
      rw [hmem] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  rw [hfin, mul_one, hprod] at hPR
  exact hPR
end Local
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Main
variable {X : Fields} {Pr : Primes X}
variable {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} (mu : Tup X.F X.E X.K S)
theorem prod_twist (hX : X.Ok) (hsel : IsSel X sel)
    (hu : ∀ v : HeightOneSpectrum (𝓞 X.F), v.asIdeal.ramificationIdxIn (𝓞 X.E) = 1) {σ₀ : X.K →+* ℂ} {ξ : HChar X.E}
    (h : GlobalTheory.Mem.Col2.Reads σ₀ (mu : Chr X.F X.E X.K) ξ) {x z : X.Eˣ} (hxz : (x : X.E) = z * star (x : X.E))
    (hz : ∀ P : HeightOneSpectrum (𝓞 X.E), P.valuation X.E (z : X.E) = 1) :
    ∏ P ∈ QE sel (mu : Chr X.F X.E X.K), ξ.locK P z = 1 := by
  have hmu := (mu : Tup X.F X.E X.K S).2
  obtain ⟨⟨⟨⟨⟨_, hopen⟩, _⟩, hid⟩, hwild⟩, _⟩ := hmu
  have hw : ∀ v, Formalism.L2.DIV.wildAt X.E v ≤ (mu : Chr X.F X.E X.K).ker := fun v =>
    Formalism.L2.DIV.mem_kills.mp (Subgroup.mem_iInf.mp hwild v)
  have hid' : (Formalism.L2.DIV.idF X.F X.E).range ≤ (mu : Chr X.F X.E X.K).ker := Formalism.L2.DIV.mem_kills.mp hid
  have ht : ∀ P, ξ.TameAt P := GlobalTheory.Mem.ReadTwist.tameAt h hw
  have hF : ξ.TrivOn X.F := GlobalTheory.Mem.ReadTwist.trivOn h hid'
  have hfin : (Qprime (mu : Chr X.F X.E X.K)).Finite := by
    refine ((GlobalTheory.Mem.UnrAe.finite_ramified ξ).image (fun P => P.under (𝓞 X.F))).subset ?_
    intro v hv
    obtain ⟨P, hP, hn⟩ := (GlobalTheory.Mem.ReadTwist.mem_qprime_iff h v).mp hv
    exact ⟨P, hn, hP⟩
  have hc := exists_star_ne hX
  have hun : ∀ P, P ∉ QE sel (mu : Chr X.F X.E X.K) → conjPrime₂ P ∉ QE sel (mu : Chr X.F X.E X.K) → ξ.UnrAt P := by
    intro P h1 h2
    by_contra hn
    have hq : P.under (𝓞 X.F) ∈ Qprime (mu : Chr X.F X.E X.K) :=
      (GlobalTheory.Mem.ReadTwist.mem_qprime_iff h _).mpr ⟨P, rfl, hn⟩
    have hs : sel (P.under (𝓞 X.F)) ∈ QE sel (mu : Chr X.F X.E X.K) := by
      classical
      unfold QE
      rw [dif_pos hfin]
      exact Finset.mem_image.mpr ⟨_, hfin.mem_toFinset.mpr hq, rfl⟩
    have hu' : (sel (P.under (𝓞 X.F))).under (𝓞 X.F) = P.under (𝓞 X.F) := by
      exact HeightOneSpectrum.ext (hsel _)
    rcases (under_eq_iff hX.star_F hX.rankE hc P (sel _)).mp hu' with h3 | h3
    · exact h1 (h3 ▸ hs)
    · exact h2 (h3 ▸ hs)
  have key := inf_mul_prod hX.star_F hX.rankE hc hu hF ht (fun P hP => conjP_notMem_QE mu hX hsel hP) hun hxz hz
  rwa [inf_eq_one h x, one_mul] at key
end Main
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
section Reads
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Reads
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open scoped TensorProduct
section Reads
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E} {K : Type} [Field K] (σ : K →+* ℂ)
variable {σ}
end Reads
end GlobalTheory.Mem.Col2
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem afIso_units_inv_mul_self_eq_one (z : (AfE F E)ˣ) (Q : HeightOneSpectrum (𝓞 E)) :
    afIso F E ((z⁻¹ : (AfE F E)ˣ) : AfE F E) Q * afIso F E (z : AfE F E) Q = 1 := by
  have e := congrArg (fun r : FiniteAdeleRing (𝓞 E) E => r Q) (congrArg (afIso F E) (Units.inv_mul z))
  simp only [map_mul, map_one] at e
  exact e
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem mem_intU_of_forall_valued_afIso_eq_one {z : (AfE F E)ˣ}
    (hz : ∀ Q : HeightOneSpectrum (𝓞 E), Valued.v (afIso F E (z : AfE F E) Q) = 1) : z ∈ intU F E := by
  rw [intU, Submonoid.mem_units_iff]
  refine ⟨(mem_rInt_iff F E _).mpr fun Q => (hz Q).le, (mem_rInt_iff F E _).mpr fun Q => ?_⟩
  have e := congrArg Valued.v (afIso_units_inv_mul_self_eq_one z Q)
  rw [map_mul, hz Q, mul_one, map_one] at e
  exact e.le
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem valued_eq_one_of_valued_sub_lt_one_of_eq_one {Q : HeightOneSpectrum (𝓞 E)} {a c : Q.adicCompletion E}
    (hc : Valued.v c = 1) (h : Valued.v (a - c) < 1) : Valued.v a = 1 := by
  have e : a = (a - c) + c := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact h), hc]
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
theorem value_of_congr (h : Reads σ μ ξ) (ht : ∀ P, ξ.TameAt P) {P : HeightOneSpectrum (𝓞 E)} {u : (AfE F E)ˣ} {y : RInt F E}
    (hy : (y : AfE F E) = u) {b : 𝓞 E} (hb : b ∉ P.asIdeal) {x : Eˣ} (hx : (x : E) = b)
    (h1 : y - toRInt F E b ∈ P.asIdeal.map (toRInt F E))
    (h2 : ∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → y - 1 ∈ Q.asIdeal.map (toRInt F E)) :
    u ∈ intU F E ∧ σ ((μ u : Kˣ) : K) = ((ξ.locK P x : ℂˣ) : ℂ) := by

  have hb1 : Valued.v (algebraMap E (P.adicCompletion E) (b : E)) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact val_eq_one hb
  have hP : Valued.v (evP F P (u : AfE F E) - algebraMap E (P.adicCompletion E) (b : E)) < 1 := by
    have := valued_lt_of_mem h1
    rwa [AddSubgroupClass.coe_sub, map_sub, evP_toRInt, hy] at this
  have hQ : ∀ Q, Q ≠ P → Valued.v (evP F Q (u : AfE F E) - 1) < 1 := by
    intro Q hQ
    have := valued_lt_of_mem (h2 Q hQ)
    rwa [AddSubgroupClass.coe_sub, OneMemClass.coe_one, map_sub, map_one, hy] at this
  have hu : ∀ Q, Valued.v (afIso F E (u : AfE F E) Q) = 1 := by
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      exact valued_eq_one_of_valued_sub_lt_one_of_eq_one hb1 hP
    · exact valued_eq_one_of_valued_sub_lt_one_of_eq_one (map_one _) (hQ Q hQP)
  have huI : u ∈ intU F E := mem_intU_of_forall_valued_afIso_eq_one hu
  refine ⟨huI, ?_⟩

  set a := Neutral.B1.localIdele E P (atFin P x) with ha
  set w : (AfE F E)ˣ := finAf F E a with hw
  have hwP : afIso F E (w : AfE F E) P = algebraMap E (P.adicCompletion E) (b : E) := by
    rw [hw, afIso_finAf, ha, GlobalTheory.HeckeProduct.localIdele_snd_self, ← hx]
    rfl
  have hwQ : ∀ Q, Q ≠ P → afIso F E (w : AfE F E) Q = 1 := by
    intro Q hQ
    rw [hw, afIso_finAf, ha, GlobalTheory.HeckeProduct.localIdele_snd_ne E P Q hQ]
  have hwI : w ∈ intU F E := by
    refine mem_intU_of_forall_valued_afIso_eq_one fun Q => ?_
    by_cases hQP : Q = P
    · subst hQP
      rw [hwP]
      exact hb1
    · rw [hwQ Q hQP]
      exact map_one _

  set t : (AfE F E)ˣ := u * w⁻¹ with ht_def
  have hut : u = t * w := by rw [ht_def, inv_mul_cancel_right]
  have htI : t ∈ intU F E := Subgroup.mul_mem _ huI (Subgroup.inv_mem _ hwI)
  have hcomp : ∀ Q, afIso F E (t : AfE F E) Q * afIso F E (w : AfE F E) Q = afIso F E (u : AfE F E) Q := by
    intro Q
    have e := congrArg (fun r : FiniteAdeleRing (𝓞 E) E => r Q) (congrArg (afIso F E) (congrArg Units.val hut))
    simp only [Units.val_mul, map_mul] at e
    exact e.symm
  have hlt : ∀ Q, Valued.v (evP F Q ((t : AfE F E) - 1)) < 1 := by
    intro Q
    rw [map_sub, map_one]
    by_cases hQP : Q = P
    · subst hQP
      have e : (evP F Q (t : AfE F E) - 1) * algebraMap E (Q.adicCompletion E) (b : E) =
          evP F Q (u : AfE F E) - algebraMap E (Q.adicCompletion E) (b : E) := by
        rw [_root_.sub_mul, one_mul]
        show afIso F E (t : AfE F E) Q * algebraMap E (Q.adicCompletion E) (b : E) - _ = afIso F E (u : AfE F E) Q - _
        rw [← hwP, hcomp]
      have e2 := congrArg Valued.v e
      rw [map_mul, hb1, mul_one] at e2
      rw [e2]
      exact hP
    · have e : evP F Q (t : AfE F E) = evP F Q (u : AfE F E) := by
        show afIso F E (t : AfE F E) Q = afIso F E (u : AfE F E) Q
        rw [← hcomp, hwQ Q hQP, mul_one]
      rw [e]
      exact hQ Q hQP
  have ht1 : ξ.1 (toIdl F E t) = 1 := map_toIdl_eq_one ht htI fun Q _ => le_exp_neg_one (hlt Q)
  have hσt : σ ((μ t : Kˣ) : K) = 1 := by
    rw [← h.apply (toIdl F E t) t (toIdl_snd t).symm, ht1]
    rfl
  have hσw : σ ((μ w : Kˣ) : K) = ((ξ.1 a : ℂˣ) : ℂ) := (h.apply a w (afIso_finAf F E a)).symm
  rw [hut, map_mul, Units.val_mul, map_mul, hσt, one_mul, hσw]
  rfl
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
theorem exists_isResChar (h : Reads σ μ ξ) (ht : ∀ P, ξ.TameAt P) (P : HeightOneSpectrum (𝓞 E)) :
    ∃ χ, IsResChar μ P χ := by
  classical
  have hne : ∀ b : 𝓞 E, b ∉ P.asIdeal → ((b : 𝓞 E) : E) ≠ 0 := by
    intro b hb h0
    apply hb
    have hb0 : b = 0 := by exact_mod_cast h0
    rw [hb0]
    exact P.asIdeal.zero_mem
  have hnm : ∀ (a : (𝓞 E ⧸ P.asIdeal)ˣ) (b : 𝓞 E), Ideal.Quotient.mk P.asIdeal b = a → b ∉ P.asIdeal := by
    intro a b hb hmem
    have h0 : Ideal.Quotient.mk P.asIdeal b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact a.ne_zero (hb ▸ h0)
  choose lift hlift using fun a : (𝓞 E ⧸ P.asIdeal)ˣ => Ideal.Quotient.mk_surjective (a : 𝓞 E ⧸ P.asIdeal)
  let xl : (𝓞 E ⧸ P.asIdeal)ˣ → Eˣ := fun a => Units.mk0 _ (hne (lift a) (hnm a _ (hlift a)))
  let f : (𝓞 E ⧸ P.asIdeal)ˣ → Kˣ := fun a => μ (finAf F E (Neutral.B1.localIdele E P (atFin P (xl a))))
  have hf : ∀ a, σ ((f a : Kˣ) : K) = ((ξ.locK P (xl a) : ℂˣ) : ℂ) := fun a => (h (Neutral.B1.localIdele E P (atFin P (xl a)))).symm
  have hwd : ∀ (x y : Eˣ) (b c : 𝓞 E), (x : E) = b → (y : E) = c → c ∉ P.asIdeal → b - c ∈ P.asIdeal →
      ξ.locK P x = ξ.locK P y := by
    intro x y b c hx hy hc hbc
    apply locK_tame (ht P)
    · rw [hy]
      exact val_eq_one hc
    · rw [hx, hy]
      have hsub : ((b : E) - (c : E)) = ((b - c : 𝓞 E) : E) := by push_cast; ring
      rw [hsub]
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem P (b - c)).mpr hbc
  have key : ∀ (a : (𝓞 E ⧸ P.asIdeal)ˣ) (b : 𝓞 E) (x : Eˣ), Ideal.Quotient.mk P.asIdeal b = a → (x : E) = b →
      σ ((f a : Kˣ) : K) = ((ξ.locK P x : ℂˣ) : ℂ) := by
    intro a b x hb hx
    rw [hf a, hwd x (xl a) b (lift a) hx rfl (hnm a _ (hlift a)) (Ideal.Quotient.eq.mp (hb.trans (hlift a).symm))]
  let χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ :=
    { toFun := f
      map_one' := by
        apply Units.ext
        apply σ.injective
        have h1 := key 1 1 1 (by simp) (by simp)
        rw [map_one, Units.val_one] at h1
        rw [h1, Units.val_one, map_one]
      map_mul' := by
        intro a c
        apply Units.ext
        apply σ.injective
        have h1 := key (a * c) (lift a * lift c) (xl a * xl c) (by rw [map_mul, hlift a, hlift c]; rfl) (by simp [xl])
        rw [map_mul, Units.val_mul] at h1
        rw [Units.val_mul, map_mul, h1, hf, hf] }
  refine ⟨χ, ?_⟩
  intro v hv u a b hb hs h1 h2
  have hbP := hnm a b hb
  have hv2 := (value_of_congr h ht (u := Units.map (RInt F E).subtype.toMonoidHom u) (y := (u : RInt F E)) rfl hbP
    (x := Units.mk0 _ (hne b hbP)) rfl h1 h2).2
  apply Units.ext
  apply σ.injective
  rw [hv2]
  exact (key a b _ hb rfl).symm
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
section Res
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv ReciprocityTheory.Neutral.Bridge.HCFR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {K : Type} [Field K] {σ : K →+* ℂ} {μ : Chr F E K} {ξ : HChar E}
theorem resChar_eq (h : Reads σ μ ξ) (ht : ∀ P, ξ.TameAt P) (P : HeightOneSpectrum (𝓞 E)) (a : (𝓞 E ⧸ P.asIdeal)ˣ)
    (b : 𝓞 E) (x : Eˣ) (hx : (x : E) = b) (hb : Ideal.Quotient.mk P.asIdeal b = a) :
    σ ((resChar μ P a : Kˣ) : K) = ((ξ.locK P x : ℂˣ) : ℂ) := by
  classical
  have p1 : ∀ c : 𝓞 E, ((toRInt F E c : RInt F E) : AfE F E) = ((c : E) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) := by
    intro c
    rfl
  have p2 : ∀ (y : E) (Q : HeightOneSpectrum (𝓞 E)), afIso F E (y ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) Q = algebraMap E (Q.adicCompletion E) y := by
    intro y Q
    rw [afIso_tmul_one]
    rfl
  have p3 : ∀ (z : (P.adicCompletion E)ˣ), afIso F E (finAf F E (Neutral.B1.localIdele E P z) : AfE F E) P = z := by
    intro z
    rw [afIso_finAf]
    exact Pi.mulSingle_eq_same (M := fun Q : HeightOneSpectrum (𝓞 E) => Q.adicCompletion E) P (z : P.adicCompletion E)
  have p4 : ∀ (z : (P.adicCompletion E)ˣ) (Q : HeightOneSpectrum (𝓞 E)), Q ≠ P → afIso F E (finAf F E (Neutral.B1.localIdele E P z) : AfE F E) Q = 1 := by
    intro z Q hQ
    rw [afIso_finAf]
    exact Pi.mulSingle_eq_of_ne (M := fun Q : HeightOneSpectrum (𝓞 E) => Q.adicCompletion E) hQ (z : P.adicCompletion E)

  have hM : ∀ (Q : HeightOneSpectrum (𝓞 E)) (z : RInt F E), afIso F E (z : AfE F E) Q = 0 → z ∈ Q.asIdeal.map (toRInt F E) := by
    intro Q z hz
    have hQ0 : (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) ≠ 0 := by
      rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
      exact Q.ne_bot
    have hone : (1 : E) ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹ := by
      rw [FractionalIdeal.coe_ideal_mul_inv Q.asIdeal Q.ne_bot]
      exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩

    have hval : ∀ q ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹, ∀ Q' : HeightOneSpectrum (𝓞 E), Q' ≠ Q →
        Q'.valuation E q ≤ 1 := by
      intro q hq Q' hQ'
      have hnle : ¬ Q.asIdeal ≤ Q'.asIdeal := by
        intro hle
        apply hQ'
        exact HeightOneSpectrum.ext ((Q.isMaximal.eq_of_le Q'.isPrime.ne_top hle).symm)
      obtain ⟨y, hyQ, hyQ'⟩ := Set.not_subset.mp hnle
      have hqy := (FractionalIdeal.mem_inv_iff hQ0).mp hq (algebraMap (𝓞 E) E y) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y, hyQ, rfl⟩)
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp hqy
      have h1 : Q'.valuation E (q * algebraMap (𝓞 E) E y) ≤ 1 := by
        rw [← hr]
        exact HeightOneSpectrum.valuation_le_one Q' r
      have h2 : Q'.valuation E (algebraMap (𝓞 E) E y) = 1 := val_eq_one hyQ'
      rw [map_mul, h2, mul_one] at h1
      exact h1
    have hint : ∀ q ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹,
        (q ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * (z : AfE F E) ∈ RInt F E := by
      intro q hq
      rw [mem_rInt_iff]
      intro Q'
      have hmul : afIso F E ((q ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * (z : AfE F E)) Q' =
          afIso F E (q ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) Q' * afIso F E (z : AfE F E) Q' := by
        rw [map_mul]
        rfl
      rw [hmul, p2, map_mul]
      by_cases hQ' : Q' = Q
      · subst hQ'
        rw [hz, map_zero, mul_zero]
        exact zero_le
      · have hz1 := (mem_rInt_iff F E (z : AfE F E)).mp z.2 Q'
        have hc : Valued.v ((algebraMap E (Q'.adicCompletion E)) q) = Q'.valuation E q :=
          IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) Q' q
        rw [hc]
        exact mul_le_one' (hval q hq Q' hQ') hz1
    have key : ∀ t ∈ (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * (Q.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹,
        ∃ w ∈ Q.asIdeal.map (toRInt F E), (w : AfE F E) = (t ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * (z : AfE F E) := by
      intro t ht'
      refine FractionalIdeal.mul_induction_on ht' ?_ ?_
      · intro i hi j hj
        obtain ⟨i', hi', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hi
        refine ⟨toRInt F E i' * ⟨_, hint j hj⟩, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hi'), ?_⟩
        rw [Subring.coe_mul, p1, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      · rintro x y ⟨w1, hw1, e1⟩ ⟨w2, hw2, e2⟩
        refine ⟨w1 + w2, Ideal.add_mem _ hw1 hw2, ?_⟩
        rw [Subring.coe_add, e1, e2, TensorProduct.add_tmul, add_mul]
    obtain ⟨w, hw, ew⟩ := key 1 hone
    have hwz : w = z := by
      apply Subtype.ext
      rw [ew, ← Algebra.TensorProduct.one_def, one_mul]
    exact hwz ▸ hw
  have hbP : b ∉ P.asIdeal := by
    intro hmem
    have h0 : Ideal.Quotient.mk P.asIdeal b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact a.ne_zero (hb ▸ h0)
  have hux : Formalism.L2.Host.IsUnitAt P (atFin P x) := by
    show Valued.v (algebraMap E (P.adicCompletion E) (x : E)) = 1
    have hc : Valued.v ((algebraMap E (P.adicCompletion E)) (x : E)) = P.valuation E (x : E) :=
      IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) P (x : E)
    rw [hc, hx]
    exact val_eq_one hbP
  have hyU : finAf F E (Neutral.B1.localIdele E P (atFin P x)) ∈ intU F E :=
    (GlobalTheory.Mem.ReadTwist.finAf_mem_intU_iff _).mpr (GlobalTheory.Mem.ReadTwist.local_mem_unitIdl hux)
  let u : (RInt F E)ˣ := Submonoid.unitsEquivUnitsType _ ⟨_, hyU⟩
  have hu : ((u : RInt F E) : AfE F E) = (finAf F E (Neutral.B1.localIdele E P (atFin P x)) : AfE F E) := rfl
  have hs : Units.map (RInt F E).subtype.toMonoidHom u ∈ suppAt E (P.under (𝓞 F)) :=
    GlobalTheory.Mem.ReadTwist.local_mem_suppAt P _
  have hA : (u : RInt F E) - toRInt F E b ∈ P.asIdeal.map (toRInt F E) := by
    apply hM
    rw [AddSubgroupClass.coe_sub, map_sub, hu, p1]
    show afIso F E _ P - afIso F E _ P = 0
    rw [p3, p2]
    show algebraMap E (P.adicCompletion E) (x : E) - _ = 0
    rw [hx, sub_self]
  have hB : ∀ Q : HeightOneSpectrum (𝓞 E), Q ≠ P → (u : RInt F E) - 1 ∈ Q.asIdeal.map (toRInt F E) := by
    intro Q hQ
    apply hM
    rw [AddSubgroupClass.coe_sub, map_sub, hu, OneMemClass.coe_one, map_one]
    show afIso F E _ Q - 1 = 0
    rw [p4 _ Q hQ, sub_self]
  have hex := exists_isResChar h ht P
  have hIs := hex.choose_spec (P.under (𝓞 F)) rfl u a b hb hs hA hB
  have hv := (value_of_congr h ht (u := Units.map (RInt F E).subtype.toMonoidHom u) (y := (u : RInt F E)) rfl hbP hx hA hB).2
  rw [Formalism.L2.DIV.resChar, dif_pos hex, ← hIs]
  exact hv
end Res
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
namespace GlobalTheory.NormOneUnit
open Classical
theorem prod_muAt : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (e : Fin R.m → X.Tau → ℤ) (m0 : Fin R.m → Formalism.L2.Host.HChar X.E) (eta : Formalism.L2.Host.HChar X.E), X.Ok → Pr.Ok → IsSel X sel → (∀ i, Pr.g i ∈ S) → (∀ v : HeightOneSpectrum (𝓞 X.F), v.asIdeal.ramificationIdxIn (𝓞 X.E) = 1) → Ch.Tied σ₀ (fun j τ => (e j τ : ℚ)) m0 eta → ∀ (j : Fin R.m) (z : X.E), z * star z = 1 → IsIntegral ℤ z → σ₀ (∏ P : rowSG Pr sel mu, muAt Ch sel mu cst j.1 P z) = ∏ τ, X.embC σ₀ τ z ^ (-(e j τ)) := by
  intro X Pr R Ch sel S mu cs σ₀ e m0 eta hX hPr hsel hS hu hT j z hz hzi
  have hzs : IsIntegral ℤ (star z) := hzi.map (starRingEnd X.E).toIntAlgHom
  have hbb : (⟨z, hzi⟩ : 𝓞 X.E) * ⟨star z, hzs⟩ = 1 := by
    ext1
    exact hz
  have hunit : ∀ P : HeightOneSpectrum (𝓞 X.E), IsUnit (redP P z) := by
    intro P
    have h1 : redP P z = Ideal.Quotient.mk P.asIdeal (⟨z, hzi⟩ : 𝓞 X.E) := reduction_coe P ⟨z, hzi⟩
    have hm : Ideal.Quotient.mk P.asIdeal (⟨z, hzi⟩ : 𝓞 X.E) * Ideal.Quotient.mk P.asIdeal ⟨star z, hzs⟩ = 1 :=
      (map_mul (Ideal.Quotient.mk P.asIdeal) _ _).symm.trans ((congrArg _ hbb).trans (map_one _))
    rw [h1]
    exact ⟨⟨_, _, hm, (mul_comm _ _).trans hm⟩, rfl⟩
  have hmv : ∀ P : rowSG Pr sel mu, muAt Ch sel mu cs j.1 P z =
      (((if P.1 ∈ Pr.vGs then chiP Ch P.1 j.1 else (resChar (mu : Chr X.F X.E X.K) P.1)⁻¹)
        (hunit P.1).unit : X.Kˣ) : X.K) := by
    intro P
    unfold muAt
    rw [GlobalTheory.LastSteps.locChar_unit _ _ (hunit P.1)]
    unfold LocE.unitV
    rw [dif_pos (hunit P.1)]
  have hdis := disjoint_vGs_QE mu hPr hsel hS
  have hsplit : σ₀ (∏ P : rowSG Pr sel mu, muAt Ch sel mu cs j.1 P z) =
      (∏ w ∈ Pr.vGs, σ₀ ((chiP Ch w j.1 (hunit w).unit : X.Kˣ) : X.K)) *
      ∏ P ∈ QE sel (mu : Chr X.F X.E X.K),
        σ₀ (((resChar (mu : Chr X.F X.E X.K) P)⁻¹ (hunit P).unit : X.Kˣ) : X.K) := by
    rw [map_prod, Finset.prod_congr rfl (fun P _ => by rw [hmv P])]
    rw [Finset.prod_coe_sort (rowSG Pr sel mu) (fun P => σ₀ ((((if P ∈ Pr.vGs then chiP Ch P j.1
      else (resChar (mu : Chr X.F X.E X.K) P)⁻¹) (hunit P).unit : X.Kˣ) : X.K)))]
    rw [show rowSG Pr sel mu = Pr.vGs ∪ QE sel (mu : Chr X.F X.E X.K) from rfl, Finset.prod_union hdis]
    congr 1
    · exact Finset.prod_congr rfl (fun w hw => by rw [if_pos hw])
    · exact Finset.prod_congr rfl (fun P hP => by rw [if_neg (Finset.disjoint_right.mp hdis hP)])
  have hzu : z * star z = 1 := hz
  let zu : X.Eˣ := ⟨z, star z, hz, (mul_comm _ _).trans hz⟩
  have hmu0 := hT.mu0 j
  have hG : ∀ w ∈ Pr.vGs, σ₀ ((chiP Ch w j.1 (hunit w).unit : X.Kˣ) : X.K) =
      (((m0 j).locK w zu : ℂˣ) : ℂ)⁻¹ := by
    intro w hw
    have ha := hmu0.atg ⟨w, hw⟩ zu ⟨z, hzi⟩ (hunit w).unit rfl
      (by rw [IsUnit.unit_spec]; exact reduction_coe w ⟨z, hzi⟩)
    rw [ha]
    simp only [chiP, chiAt, extChi, dif_pos hw, dif_pos j.2, Fin.eta, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  have hbP : ∀ P : HeightOneSpectrum (𝓞 X.E), (⟨z, hzi⟩ : 𝓞 X.E) ∉ P.asIdeal := fun P hb =>
    P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb ⟨⟨_, _, hbb, (mul_comm _ _).trans hbb⟩, rfl⟩)
  have hzv : ∀ P : HeightOneSpectrum (𝓞 X.E), P.valuation X.E (zu : X.E) = 1 := fun P =>
    val_eq_one (b := (⟨z, hzi⟩ : 𝓞 X.E)) (hbP P)
  obtain ⟨x, hx⟩ := exists_quot (exists_star_ne hX) hz
  have hunr : ∀ P, P ∉ Pr.vGs → conjPrime₂ P ∉ Pr.vGs → (m0 j).UnrAt P := fun P h1 h2 =>
    hmu0.unr P (fun i => GlobalTheory.MuConj.g_notMem hPr P h1 h2 i)
  have key := inf_mul_prod hX.star_F hX.rankE (exists_star_ne hX) hu hmu0.triv hmu0.tame
    (fun P hP => conjP_notMem_vGs hPr hP) hunr (x := x) (z := zu) hx hzv
  obtain ⟨⟨⟨⟨⟨hrat, hopen⟩, _⟩, _⟩, hwild⟩, _⟩ := (mu : Tup X.F X.E X.K S).2
  obtain ⟨ξ, hξ⟩ := GlobalTheory.Mem.ReadEx.exists_reads σ₀ (mu : Chr X.F X.E X.K) (Formalism.L2.DIV.mem_kills.mp hrat) hopen
  have htξ : ∀ P, ξ.TameAt P := GlobalTheory.Mem.ReadTwist.tameAt hξ (fun v =>
    Formalism.L2.DIV.mem_kills.mp (Subgroup.mem_iInf.mp hwild v))
  have htw := prod_twist mu hX hsel hu hξ hx hzv
  have hQ : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K),
      σ₀ (((resChar (mu : Chr X.F X.E X.K) P)⁻¹ (hunit P).unit : X.Kˣ) : X.K) = (((ξ.locK P zu : ℂˣ) : ℂ))⁻¹ := by
    intro P _
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv₀,
      resChar_eq hξ htξ P _ ⟨z, hzi⟩ zu rfl (by rw [IsUnit.unit_spec]; exact (reduction_coe P ⟨z, hzi⟩).symm)]
  have hQ1 : ∏ P ∈ QE sel (mu : Chr X.F X.E X.K), (((ξ.locK P zu : ℂˣ) : ℂ))⁻¹ = 1 := by
    rw [Finset.prod_inv_distrib, ← Units.coe_prod, htw, Units.val_one, inv_one]
  have hG1 : ∏ w ∈ Pr.vGs, (((m0 j).locK w zu : ℂˣ) : ℂ)⁻¹ = (((m0 j).inf x : ℂˣ) : ℂ) := by
    rw [Finset.prod_inv_distrib, ← Units.coe_prod, eq_inv_of_mul_eq_one_right key, Units.val_inv_eq_inv_val, inv_inv]
  rw [hsplit, Finset.prod_congr rfl hG, Finset.prod_congr rfl hQ, hQ1, mul_one, hG1]
  obtain ⟨n, hn, hinf⟩ := hmu0.inf
  rw [hinf x]
  refine Finset.prod_congr rfl (fun τ _ => ?_)
  have hn' : n τ = 2 * -(e j τ) := by
    have h3 := hn τ
    simp only at h3
    exact_mod_cast h3
  have ha : (X.embC σ₀ τ) (x : X.E) ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  have hc0 : starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) ≠ 0 := (map_ne_zero _).mpr ha
  have hcj : (X.embC σ₀ τ) (star (x : X.E)) = starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := hX.conjE _ _
  have hzφ : (X.embC σ₀ τ) z = (X.embC σ₀ τ) (x : X.E) / starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := by
    have h2 : (X.embC σ₀ τ) (x : X.E) = (X.embC σ₀ τ) z * starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := by
      rw [← hcj, ← map_mul, ← hx]
    rw [eq_div_iff hc0, ← h2]
  have hsq : ((X.embC σ₀ τ) (x : X.E) / ((‖(X.embC σ₀ τ) (x : X.E)‖ : ℝ) : ℂ)) ^ (2 : ℤ) =
      (X.embC σ₀ τ) (x : X.E) / starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := by
    have hnorm : ((‖(X.embC σ₀ τ) (x : X.E)‖ : ℝ) : ℂ) ^ 2 =
        (X.embC σ₀ τ) (x : X.E) * starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [zpow_two, div_mul_div_comm, ← pow_two, ← pow_two, hnorm, div_eq_div_iff (mul_ne_zero ha hc0) hc0]
    ring
  rw [hn', zpow_mul, hsq, ← hzφ]
end GlobalTheory.NormOneUnit
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
namespace GlobalTheory.KFiDat
theorem termLaw_of_xi : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), t.X.Ok → IsSel t.X t.sel → (∀ i, t.Pr.g i ∈ t.S) → (∀ v, t.Pr.T v ∈ t.S) → (∀ l ∈ D.host.small, l ∈ t.S) → D.host.q ∈ t.S → (∃ eta, t.Ch.Tied t.glob.σ₀ (fun j τ => (D.hc (t.seam.iT τ)).e j) t.glob.mu0 eta) → ∀ u μ i, i < D.R.m → ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)) (γ : UF t.X.E (D.R.N (i + 1))) (k : t.X.K), gmap γ.1 ((t.rd u μ).N (i + 1) c') = (t.rd u μ).N (i + 1) c' → (∀ x, ∀ z ∈ mulLat (t.rd u μ).lev (homAt (t.rd u μ).SS ((t.rd u μ).N i c) ((t.rd u μ).N (i + 1) c')), (t.rd u μ).Xi i c c' (x + z) = (t.rd u μ).Xi i c c' x) → (∀ x, (t.rd u μ).Xi i c c' (γ.1.toLinearMap ∘ₗ x) * t.seam.σ₀ (∏ P : rowSG t.Pr t.sel (t.tup μ), muAt t.Ch t.sel (t.tup μ) (t.cst μ) i P ((LinearEquiv.det γ.1 : t.X.Eˣ) : t.X.E)) = t.seam.σ₀ k * (t.rd u μ).Xi i c c' x) → TermLaw (t.O u μ) i c c' (matE t.seam γ.1, t.seam.σ₀ k) := by
  intro D L hT Gi Gl K Y cX ex t hX hsel hgS hTS h2S hqS hTied u μ i hi c c' γ k hγ hΞ hXi
  obtain ⟨eta, hTied⟩ := hTied
  have hok := t.seam_ok
  obtain ⟨hSS, hlev, -⟩ := t.rd_chain u μ
  set z : t.X.E := ((LinearEquiv.det γ.1 : t.X.Eˣ) : t.X.E) with hz
  have hz0 : z ≠ 0 := Units.ne_zero _
  have hSD' : IsSDLat D.host.E _ (t.seam.lat ((t.rd u μ).N (i + 1) c')) :=
    t.O_lat u μ (i + 1) c' ▸ ((t.O u μ).lat (i + 1) c').2
  obtain ⟨hzs, hzi, hprod1⟩ := GlobalTheory.T.det_unitaryStabiliser_selfDualLattice_normOne D t.X t.seam t.χ hok t.χ_ok _ _ hSD' γ hγ
  let eZ : Fin D.R.m → t.X.Tau → ℤ := fun j τ => (D.chTw u μ).sDiv j (t.seam.iT τ) + ((D.R.N j / 2 : ℕ) : ℤ)
  have heZ : ∀ j τ, ((eZ j τ : ℤ) : ℚ) = (D.hc (t.seam.iT τ)).e j := by
    intro j τ
    have h1 := (D.chTw u μ).sDiv_eq j j.2 (t.seam.iT τ)
    rw [D.hcW_e] at h1
    obtain ⟨m, hm⟩ := rank_even D.R j
    have h2 : ((D.R.N j / 2 : ℕ) : ℚ) = (D.R.N j : ℚ) / 2 := by
      rw [hm]; push_cast; rw [show m + m = 2 * m by ring, Nat.mul_div_cancel_left _ two_pos]; push_cast; ring
    simp only [eZ]
    rw [Int.cast_add, h1, Int.cast_natCast, h2, sExp, Nat.add_sub_cancel]
    ring
  have hTied' : t.Ch.Tied t.glob.σ₀ (fun j τ => ((eZ j τ : ℤ) : ℚ)) t.glob.mu0 eta := by
    have e : (fun j τ => ((eZ j τ : ℤ) : ℚ)) = (fun j τ => (D.hc (t.seam.iT τ)).e j) := funext fun j => funext fun τ => heZ j τ
    rw [e]; exact hTied
  have hP := GlobalTheory.NormOneUnit.prod_muAt t.Ch t.sel (t.tup μ) (t.cst μ) t.glob.σ₀ eZ t.glob.mu0 eta hX t.pr_ok hsel hgS
    (GlobalTheory.T.columnField_ramificationIdxIn_eq_one D t.X t.seam hX hok) hTied' ⟨i, hi⟩ z hzs hzi
  rw [t.glob_σ] at hP
  set M := t.seam.σ₀ (∏ P : rowSG t.Pr t.sel (t.tup μ), muAt t.Ch t.sel (t.tup μ) (t.cst μ) i P z) with hMdef
  have hw0 : ∀ τ, t.X.embC t.seam.σ₀ τ z ≠ 0 := fun τ => (map_ne_zero _).2 hz0
  have hP' : M = ∏ τ, t.X.embC t.seam.σ₀ τ z ^ (-(eZ ⟨i, hi⟩ τ)) := hP
  have hM0 : M ≠ 0 := by
    rw [hP']
    exact Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (hw0 τ)
  have hk : ∀ x, (t.rd u μ).Xi i c c' (γ.1.toLinearMap ∘ₗ x) = (t.seam.σ₀ k / M) * (t.rd u μ).Xi i c c' x := by
    intro x
    have := hXi x
    field_simp
    linear_combination this
  have hA : TaylorLogMetric.admitted D _ _ (t.seam.lat ((t.rd u μ).N i c)) (t.seam.lat ((t.rd u μ).N (i + 1) c')) := by
    rw [← t.O_lat, ← t.O_lat]
    exact ⟨rank_even _ _, rank_even _ _, ((t.O u μ).lat i c).2, ((t.O u μ).lat (i + 1) c').2⟩
  have hSSc : ∀ P ∈ (t.rd u μ).SS, conjPrime₂ P ∉ (t.rd u μ).SS := by
    rw [hSS]
    exact GlobalTheory.T.memberBadPrimes_no_conjugatePair t.sel (t.tup μ) hX t.pr_ok hsel (t.word u) (hTS _) hgS
  have h2q : ∀ P ∈ (t.rd u μ).SS, ((D.host.QS : ℕ) : 𝓞 t.X.E) ∉ P.asIdeal ∧ ((D.host.q : ℕ) : 𝓞 t.X.E) ∉ P.asIdeal := by
    intro P hP
    rw [hSS] at hP
    obtain ⟨p, hp, hpP, hk⟩ := sall_nat t.sel (t.tup μ) t.pr_ok hsel (t.word u) hP
    have hp2 : p ∉ D.host.small ∧ p ≠ D.host.q := by
      rcases hk with e | ⟨j, e⟩ | hn
      · rw [e, t.T_rec]; exact ⟨UpperTheory.Small.not_mem_of_mod D.host (D.T_mod_cond u), D.T_ne_q u⟩
      · rw [e, t.g_rec]; exact ⟨UpperTheory.Ram.g_notMem_small D j, GlobalTheory.ShortOwnCompare.level_ne_q D j⟩
      · exact ⟨fun e => hn (h2S _ e), fun e => hn (e ▸ hqS)⟩
    have key : ∀ l : ℕ, l.Prime → l ≠ p → ((l : ℕ) : 𝓞 t.X.E) ∉ P.asIdeal := by
      intro l hl hlp hlP
      have hc : IsCoprime ((p : ℕ) : 𝓞 t.X.E) ((l : ℕ) : 𝓞 t.X.E) := by
        have h1 := (Nat.coprime_primes hp hl).2 (Ne.symm hlp)
        have h2 := (Nat.isCoprime_iff_coprime.2 h1).map (Int.castRingHom (𝓞 t.X.E))
        simpa using h2
      obtain ⟨a, b, hab⟩ := hc
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
        (hab ▸ add_mem (P.asIdeal.mul_mem_left a hpP) (P.asIdeal.mul_mem_left b hlP)))
    exact ⟨UpperTheory.Ram.natCast_notMem_of_coprime P.isPrime.ne_top hpP
      ((Nat.Prime.coprime_iff_not_dvd hp).2 (UpperTheory.Small.not_dvd_QS D.host hp hp2.1)).symm, key _ D.host.hyp.1 hp2.2.symm⟩
  have hlev0 : 0 < (t.rd u μ).lev := by
    rw [hlev]
    exact modulus_pos t.sel (t.tup μ) (t.cst μ) (t.word u) (t.pr_ok.T_prime _).pos
  have key := GlobalTheory.KerLaw.thC_left_stab D t.X t.seam t.cc t.δ t.B t.χ t.cD hok t.cc_ok t.δ_ok t.χ_ok _ _ _ _ hA
    (t.rd u μ).SS (t.rd u μ).lev ((t.rd u μ).Xi i c c') hlev0 hSSc h2q hΞ γ hγ _ hk
  have hdet : (matE t.seam γ.1).det = t.seam.iE z := by
    rw [matE]
    change ((t.seam.iE : t.X.E →+* D.host.E).mapMatrix (LinearMap.toMatrix' γ.1.toLinearMap)).det = _
    rw [← RingHom.map_det, LinearMap.det_toMatrix', hz, LinearEquiv.coe_det]
    rfl
  refine ⟨by rw [hdet]; exact (map_ne_zero _).2 hz0, t.seam.σ₀ k / M, fun w => ?_, ?_⟩
  · rw [t.O_Th]
    unfold KerRead.Th Seam.push
    refine (congrArg _ ?_).trans (key (fun τ => w (t.seam.iT τ)))
    funext τ
    refine congrArg (· * Matrix.of (w (t.seam.iT τ))) ?_
    ext a b
    simp only [matE, Matrix.map_apply]
    exact (hok.1 τ _).symm
  · show t.seam.σ₀ k = t.seam.σ₀ k / M * ∏ τ, TaylorLogMetric.embT D τ (matE t.seam γ.1).det ^ (-(D.chTw u μ).sDiv i τ)
    rw [hdet]
    have hw : ∀ τ, t.X.embC t.seam.σ₀ τ z = TaylorLogMetric.embT D (t.seam.iT τ) (t.seam.iE z) := fun τ => hok.1 τ z
    have hR : ∏ τ, TaylorLogMetric.embT D τ (t.seam.iE z) ^ (-(D.chTw u μ).sDiv i τ) =
        ∏ τ, t.X.embC t.seam.σ₀ τ z ^ (-(D.chTw u μ).sDiv i (t.seam.iT τ)) :=
      (Fintype.prod_equiv t.seam.iT _ _ fun τ => by rw [hw]).symm
    have h1 : ∏ τ, t.X.embC t.seam.σ₀ τ z = 1 := by
      rw [← hprod1]
      exact Fintype.prod_equiv t.seam.iT _ _ fun τ => hw τ
    have hM' : M = ∏ τ, t.X.embC t.seam.σ₀ τ z ^ (-(D.chTw u μ).sDiv i (t.seam.iT τ)) := by
      rw [hP']
      simp only [eZ]
      have e1 : ∀ τ, t.X.embC t.seam.σ₀ τ z ^ (-((D.chTw u μ).sDiv i (t.seam.iT τ) + ((D.R.N i / 2 : ℕ) : ℤ))) =
          t.X.embC t.seam.σ₀ τ z ^ (-(D.chTw u μ).sDiv i (t.seam.iT τ)) * t.X.embC t.seam.σ₀ τ z ^ (-((D.R.N i / 2 : ℕ) : ℤ)) :=
        fun τ => by rw [neg_add, zpow_add₀ (hw0 τ)]
      rw [Finset.prod_congr rfl fun τ _ => e1 τ, Finset.prod_mul_distrib, Finset.prod_zpow, h1, one_zpow, mul_one]
    rw [hR, ← hM']
    field_simp
end GlobalTheory.KFiDat
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), t.X.Ok → IsSel t.X t.sel → (∀ i, t.Pr.g i ∈ t.S) → (∀ v, t.Pr.T v ∈ t.S) → (∀ l ∈ D.host.small, l ∈ t.S) → D.host.q ∈ t.S → (∃ eta, t.Ch.Tied t.glob.σ₀ (fun j τ => (D.hc (t.seam.iT τ)).e j) t.glob.mu0 eta) → ∀ u μ i, i < D.R.m → ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)) (γ : UF t.X.E (D.R.N (i + 1))) (k : t.X.K), gmap γ.1 ((t.rd u μ).N (i + 1) c') = (t.rd u μ).N (i + 1) c' → (∀ x, ∀ z ∈ mulLat (t.rd u μ).lev (homAt (t.rd u μ).SS ((t.rd u μ).N i c) ((t.rd u μ).N (i + 1) c')), (t.rd u μ).Xi i c c' (x + z) = (t.rd u μ).Xi i c c' x) → (∀ x, (t.rd u μ).Xi i c c' (γ.1.toLinearMap ∘ₗ x) * t.seam.σ₀ (∏ P : rowSG t.Pr t.sel (t.tup μ), muAt t.Ch t.sel (t.tup μ) (t.cst μ) i P ((LinearEquiv.det γ.1 : t.X.Eˣ) : t.X.E)) = t.seam.σ₀ k * (t.rd u μ).Xi i c c' x) → TermLaw (t.O u μ) i c c' (matE t.seam γ.1, t.seam.σ₀ k) := by
  first | exact @GlobalTheory.KFiDat.termLaw_of_xi | exact GlobalTheory.KFiDat.termLaw_of_xi | (intros; apply GlobalTheory.KFiDat.termLaw_of_xi <;> assumption)
