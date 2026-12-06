-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_hwOf_fonOf_cmpOf__598e532f2864
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:36:14.485704+00:00
-- url     : https://prove2.me/submissions/7ad95545-3d01-4886-b3be-6423d04907ba

import Mathlib
import Definitions.hex_8a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwOfFonOfCmpOf
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_72.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwOfFonOfCmpOfStatement
import Theorems.hex_1b.hex_a5.Thm_GlobalTheory_AwayNorm_exists_normed_away
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_52.hex_b8.Thm_GlobalTheory_Cyc_act_X
import Theorems.hex_62.hex_a5.Thm_GlobalTheory_Cyc_act_apply
import Theorems.hex_12.hex_b7.Thm_GlobalTheory_Cyc_act_unique
import Theorems.hex_f5.hex_ad.Thm_GlobalTheory_Cyc_cyc_natCast
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_Cyc_exists_integral_cyclotomicChar
import Theorems.hex_98.hex_25.Thm_GlobalTheory_Cyc_exists_invariant_basis
import Theorems.hex_2b.hex_b4.Thm_GlobalTheory_Decompl_FixL_fixSub_ladic
import Theorems.hex_6e.hex_32.Thm_GlobalTheory_Decompl_fixSub_nearPi_complete
import Theorems.hex_f6.hex_95.Thm_GlobalTheory_Decompl_mem_fixSub
import Theorems.hex_43.hex_23.Thm_GlobalTheory_EtaleBasis_descend_lat
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_EtaleBasis_fixH_iff
import Theorems.hex_54.hex_7a.Thm_GlobalTheory_EtaleBasis_frob_comm_gal
import Theorems.hex_44.hex_26.Thm_GlobalTheory_EtaleExact_sep_RW
import Theorems.hex_89.hex_9b.Thm_GlobalTheory_EvalIdem_component_algebraMap
import Theorems.hex_f3.hex_cc.Thm_GlobalTheory_EvalIdem_component_teich
import Theorems.hex_17.hex_71.Thm_GlobalTheory_EvalIdem_const_eq
import Theorems.hex_15.hex_a0.Thm_GlobalTheory_ExpImage_FilB_le_Lat
import Theorems.hex_18.hex_9f.Thm_GlobalTheory_ExpImage_mem_FilB_of_forall_Lat
import Theorems.hex_26.hex_cb.Thm_GlobalTheory_ExpImage_pow_mul_mem_Lat_iff
import Theorems.hex_14.hex_bb.Thm_GlobalTheory_FrobDescent_meet_RW
import Theorems.hex_e2.hex_53.Thm_GlobalTheory_HWL_BanachEval_Bdd_continuous
import Theorems.hex_4c.hex_77.Thm_GlobalTheory_HWL_BanachEval_crisFrobenius_periodT_eq_prime_smul
import Theorems.hex_0b.hex_3f.Thm_GlobalTheory_HWL_BanachEval_ev_C_mul
import Theorems.hex_d5.hex_4b.Thm_GlobalTheory_HWL_BanachEval_ev_add
import Theorems.hex_ce.hex_98.Thm_GlobalTheory_HWL_BanachEval_ev_map
import Theorems.hex_65.hex_ff.Thm_GlobalTheory_HWL_BanachEval_ev_mul
import Theorems.hex_ac.hex_f2.Thm_GlobalTheory_HWL_BanachEval_frob_injective
import Theorems.hex_c0.hex_58.Thm_GlobalTheory_HWL_BanachEval_frob_root
import Theorems.hex_8c.hex_97.Thm_GlobalTheory_HWL_BanachEval_hasSum_ev
import Theorems.hex_b2.hex_27.Thm_GlobalTheory_HWL_BanachEval_hasSum_map
import Theorems.hex_b9.hex_9c.Thm_GlobalTheory_HWL_BanachEval_hasSum_subst
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_HWL_BanachEval_sc_log
import Theorems.hex_d3.hex_46.Thm_GlobalTheory_HWL_BanachEval_sc_map
import Theorems.hex_ee.hex_a9.Thm_GlobalTheory_HWL_BanachEval_sum_letE
import Theorems.hex_6d.hex_3b.Thm_GlobalTheory_HWL_BanachEval_sum_letE_const
import Theorems.hex_03.hex_49.Thm_GlobalTheory_HWL_BanachEval_sum_letE_mul
import Theorems.hex_c6.hex_27.Thm_GlobalTheory_HWL_BanachEval_tendsto_ev
import Theorems.hex_7d.hex_90.Thm_GlobalTheory_HWL_BanachModel_away_OL
import Theorems.hex_ef.hex_ba.Thm_GlobalTheory_HWL_BanachModel_bounded
import Theorems.hex_3f.hex_b6.Thm_GlobalTheory_HWL_BanachModel_closed_of_lat
import Theorems.hex_dc.hex_82.Thm_GlobalTheory_HWL_BanachModel_continuous_of_alg
import Theorems.hex_e1.hex_4e.Thm_GlobalTheory_HWL_BanachModel_exists_ext
import Theorems.hex_d4.hex_4c.Thm_GlobalTheory_HWL_BanachModel_ext_away
import Theorems.hex_c5.hex_32.Thm_GlobalTheory_HWL_BanachModel_log_tendsto
import Theorems.hex_d2.hex_4c.Thm_GlobalTheory_HWL_BanachModel_norm_l
import Theorems.hex_c6.hex_c5.Thm_GlobalTheory_HWL_BanachModel_pow_decay
import Theorems.hex_6c.hex_cb.Thm_GlobalTheory_HWL_Cmp_nonempty_wCmp
import Theorems.hex_41.hex_b3.Thm_GlobalTheory_HWL_Coord_Lg_eq_zero_iff
import Theorems.hex_f0.hex_38.Thm_GlobalTheory_HWL_Coord_Lg_inv
import Theorems.hex_7b.hex_7c.Thm_GlobalTheory_HWL_Coord_Lg_mul
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_HWL_Coord_Lg_neg
import Theorems.hex_bc.hex_75.Thm_GlobalTheory_HWL_Coord_Lg_pow
import Theorems.hex_f4.hex_7b.Thm_GlobalTheory_HWL_Coord_dvd_pow_sub_one
import Theorems.hex_3d.hex_33.Thm_GlobalTheory_HWL_Coord_exists_coord
import Theorems.hex_b7.hex_f6.Thm_GlobalTheory_HWL_Coord_le_v_iff
import Theorems.hex_3e.hex_03.Thm_GlobalTheory_HWL_Coord_mem_of_norm_Lg_lt
import Theorems.hex_6d.hex_78.Thm_GlobalTheory_HWL_Coord_norm_Lg
import Theorems.hex_c7.hex_3c.Thm_GlobalTheory_HWL_Coord_norm_le_iff_dvd
import Theorems.hex_21.hex_61.Thm_GlobalTheory_HWL_Coord_norm_le_of_v_le
import Theorems.hex_61.hex_42.Thm_GlobalTheory_HWL_Coord_two_adic_cases
import Theorems.hex_99.hex_26.Thm_GlobalTheory_HWL_Coord_v_eq_iff
import Theorems.hex_4e.hex_3a.Thm_GlobalTheory_HWL_EtMod_exists_et
import Theorems.hex_d5.hex_af.Thm_GlobalTheory_HWL_EtMod_gRW_mul
import Theorems.hex_80.hex_f6.Thm_GlobalTheory_HWL_EtMod_phi_gRW
import Theorems.hex_7e.hex_80.Thm_GlobalTheory_HWL_EtMod_res_eq_one_iff
import Theorems.hex_67.hex_53.Thm_GlobalTheory_HWL_GroupLayer_nonempty_gamS
import Theorems.hex_da.hex_cb.Thm_GlobalTheory_HWL_InvCont_conv_XX_pow_mul
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_HWL_InvCont_exists_logS_div
import Theorems.hex_16.hex_01.Thm_GlobalTheory_HWL_InvCont_letter_formal
import Theorems.hex_62.hex_d2.Thm_GlobalTheory_HWL_InvCont_logS_const
import Theorems.hex_8c.hex_25.Thm_GlobalTheory_HWL_InvCont_logS_deriv
import Theorems.hex_e9.hex_52.Thm_GlobalTheory_HWL_InvCont_map_QQ
import Theorems.hex_9d.hex_58.Thm_GlobalTheory_HWL_InvCont_map_cyc
import Theorems.hex_93.hex_44.Thm_GlobalTheory_HWL_InvCont_mul_letter
import Theorems.hex_25.hex_3d.Thm_GlobalTheory_HWL_InvCont_one_letter
import Theorems.hex_ee.hex_c1.Thm_GlobalTheory_HWL_InvCont_pinned
import Theorems.hex_a7.hex_53.Thm_GlobalTheory_HWL_InvCont_to_letters
import Theorems.hex_49.hex_8e.Thm_GlobalTheory_HWL_IoLayer_actT_tilt
import Theorems.hex_46.hex_31.Thm_GlobalTheory_HWL_IoLayer_assemble
import Theorems.hex_60.hex_a8.Thm_GlobalTheory_HWL_IoLayer_cst_apply
import Theorems.hex_a5.hex_2e.Thm_GlobalTheory_HWL_IoLayer_gRA_teich
import Theorems.hex_61.hex_99.Thm_GlobalTheory_HWL_IoLayer_inclR_gRA
import Theorems.hex_cd.hex_ea.Thm_GlobalTheory_HWL_IoLayer_io_binomial
import Theorems.hex_33.hex_f1.Thm_GlobalTheory_HWL_IoLayer_io_zl
import Theorems.hex_3b.hex_bf.Thm_GlobalTheory_HWL_IoLayer_isUnit_inclR
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_HWL_IoLayer_let_exists
import Theorems.hex_20.hex_27.Thm_GlobalTheory_HWL_IoLayer_sigma_root
import Theorems.hex_d1.hex_85.Thm_GlobalTheory_HWL_IoLayer_teich_pow
import Theorems.hex_6f.hex_5e.Thm_GlobalTheory_HWL_IoLayer_tilt_pow
import Theorems.hex_b1.hex_a7.Thm_GlobalTheory_HWL_IoLayer_tmul_sub_one
import Theorems.hex_82.hex_79.Thm_GlobalTheory_HWL_MatDecompl_conj_io
import Theorems.hex_e0.hex_7e.Thm_GlobalTheory_HWL_MatDecompl_dvd_pow_sub
import Theorems.hex_8a.hex_3f.Thm_GlobalTheory_HWL_MatDecompl_exists_near_perfI
import Theorems.hex_db.hex_9e.Thm_GlobalTheory_HWL_MatDecompl_exists_pole_RW
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_HWL_MatDecompl_fixH_io
import Theorems.hex_6c.hex_33.Thm_GlobalTheory_HWL_MatDecompl_fixH_pi
import Theorems.hex_1e.hex_3b.Thm_GlobalTheory_HWL_MatDecompl_frob_pi
import Theorems.hex_60.hex_54.Thm_GlobalTheory_HWL_MatDecompl_isUnit_one_add_RW
import Theorems.hex_2a.hex_84.Thm_GlobalTheory_HWL_MatDecompl_isUnit_pi
import Theorems.hex_9d.hex_6b.Thm_GlobalTheory_HWL_MatDecompl_map_eq_of_mul_eq_one
import Theorems.hex_7c.hex_4b.Thm_GlobalTheory_HWL_MatDecompl_mem_fixSub_iff
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_HWL_MatDecompl_series_EE
import Theorems.hex_b6.hex_71.Thm_GlobalTheory_HWL_Ser_nonempty_wSer
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_e6.hex_49.Thm_GlobalTheory_HWL_conv_iff_sc
import Theorems.hex_67.hex_c2.Thm_GlobalTheory_HWL_exists_of_layers
import Theorems.hex_1e.hex_07.Thm_GlobalTheory_HWL_norm_integer_le_one
import Theorems.hex_e3.hex_3b.Thm_GlobalTheory_HWLBeta_exists_beta
import Theorems.hex_b3.hex_c6.Thm_GlobalTheory_HerrClassMaps_compact_GK
import Theorems.hex_12.hex_5c.Thm_GlobalTheory_HerrClassMaps_gRW_mul
import Theorems.hex_2b.hex_84.Thm_GlobalTheory_HerrClassMaps_gRW_one
import Theorems.hex_33.hex_64.Thm_GlobalTheory_HerrClassMaps_nonempty_cl
import Theorems.hex_3f.hex_5f.Thm_GlobalTheory_HerrClassMaps_phi_gRW
import Theorems.hex_13.hex_eb.Thm_GlobalTheory_IoInj_ioE_injective_saturated_inter
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_MemLoc_TiedUnif_tied_uniformiser
import Theorems.hex_91.hex_39.Thm_GlobalTheory_MemLoc_exists_isTiltOf
import Theorems.hex_e7.hex_fa.Thm_GlobalTheory_Per_Val_mem_OL_iff
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR
import Theorems.hex_68.hex_1d.Thm_GlobalTheory_T_cyclotomicFrobenius_system_continuation_open_disc
import Theorems.hex_d9.hex_06.Thm_GlobalTheory_T_cyclotomicKernel_tilt_invariants_faithful
import Theorems.hex_db.hex_c6.Thm_GlobalTheory_T_cyclotomicPowerSeriesAlgHom_action_laws
import Theorems.hex_e6.hex_42.Thm_GlobalTheory_T_cyclotomicPowerSeriesData_lev_isExpansionAtZeta
import Theorems.hex_14.hex_71.Thm_GlobalTheory_T_exists_coeffTensorAcris_with_frobenius_galois
import Theorems.hex_20.hex_9e.Thm_GlobalTheory_T_exists_cyclotomicKernelFixedBasis_wittTensorLattice
import Theorems.hex_21.hex_ea.Thm_GlobalTheory_T_exists_openDiscConvergentRing_with_expansions
import Theorems.hex_20.hex_c0.Thm_GlobalTheory_T_exists_wachLattice_matrices_gamma_phi
import Theorems.hex_0f.hex_ce.Thm_GlobalTheory_T_exists_wachModule_periodMap_to_bcris
import Theorems.hex_31.hex_5a.Thm_GlobalTheory_T_exists_weak_topology_witt_tilt_tensor
import Theorems.hex_80.hex_11.Thm_GlobalTheory_T_fixedByCyclotomicKernel_etalePhi_solution_mem_wach
import Theorems.hex_5c.hex_de.Thm_GlobalTheory_T_frobenius_sub_one_wittTensorLattice_surjective_fixed
import Theorems.hex_8c.hex_e9.Thm_GlobalTheory_T_maxUnramified_acts_on_letterIdempotent_image
import Theorems.hex_bc.hex_78.Thm_GlobalTheory_T_polynomial_teichmullerRoot_taylor_modFil
import Theorems.hex_69.hex_27.Thm_GlobalTheory_T_powerSeries_eq_C_of_subst_fixed_not_root_of_unity
import Theorems.hex_83.hex_1c.Thm_GlobalTheory_T_unramifiedIntegers_tensor_eq_letterwise_product_Ainf
import Theorems.hex_1e.hex_85.Thm_GlobalTheory_T_wachInclusionLayer_io_commutes_frobenius_galois
import Theorems.hex_40.hex_8a.Thm_GlobalTheory_T_wachInclusion_injective_saturated_inter
import Theorems.hex_37.hex_88.Thm_GlobalTheory_T_wachLattice_ainf_sandwich_invert_pi
import Theorems.hex_5b.hex_29.Thm_GlobalTheory_T_wach_lattice_free_of_crystalline
import Theorems.hex_1f.hex_6c.Thm_GlobalTheory_UnramIdem_exists_prod_hom
import Theorems.hex_30.hex_12.Thm_P2M_GlobalTheory_FrobDescent_near___a3e0ff0efcb8
import Theorems.hex_ec.hex_13.Thm_P2M_GlobalTheory_HWL_BanachEval_let__letE_2e090f662364
import Theorems.hex_eb.hex_ca.Thm_P2M_GlobalTheory_HWL_BanachEval_let__letE_df7e5b797115
import Theorems.hex_3c.hex_42.Thm_P2M_GlobalTheory_HWL_Cmp__L_apply_ec258d696dde
import Theorems.hex_53.hex_80.Thm_P2M_GlobalTheory_HWL_Cmp__L_apply_f84d1be9e8fb
import Theorems.hex_7d.hex_10.Thm_P2M_GlobalTheory_HWL_IoLayer__RA_teich_4349a93de74f
import Theorems.hex_95.hex_5d.Thm_P2M_GlobalTheory_HWL_IoLayer__root_ne_one_2fc2ce950db8
import Theorems.hex_63.hex_40.Thm_P2M_GlobalTheory_HWL_IoLayer__root_sub_not_unit_845d4fe65a1f
import Theorems.hex_dc.hex_58.Thm_P2M_GlobalTheory_HWL_IoLayer_comm___883c3623f9fd
import Theorems.hex_0e.hex_a6.Thm_P2M_GlobalTheory_HWL_IoLayer_comm___baca2cd3eef3
import Theorems.hex_32.hex_27.Thm_P2M_GlobalTheory_HWL_IoLayer_inclR__RA_510919701eaf
import Theorems.hex_67.hex_8d.Thm_P2M_GlobalTheory_HWL_IoLayer_sepRA__1c726794c691
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
namespace GlobalTheory.HWL.MatDecompl
theorem conj_io' {O E A R : Type} [CommRing O] [CommRing E] [CommRing A] [CommRing R]
    [Algebra O E] [Algebra O A] [Algebra O R] {n : Type} [Fintype n] [DecidableEq n]
    (ι : A →ₐ[O] R) (p : ℕ) (τ : A) (φ : R →ₐ[O] R) (io : E →ₐ[O] R) (S : Subring R)
    (ht : IsUnit (ι τ)) (hp : 2 ≤ p)
    (h3 : ∀ m x, Near (ι : A →+* R) p (ι τ) m x → Near (ι : A →+* R) p (ι τ) (p * m) (φ x))
    (meet : ∀ x, (∀ m, Near (ι : A →+* R) p (ι τ) m x) → ∃ r, x = (p : R) * r)
    (comp : ∀ (k : ℕ) (f : ℕ → R), (∀ i, f i ∈ S) →
      (∀ i, Near (ι : A →+* R) p (ι τ) (i + k) (f i)) →
      ∃ x ∈ S, ∀ m, Near (ι : A →+* R) p (ι τ) (m + k) (x - ∑ i ∈ Finset.range m, f i))
    (hφS : ∀ x ∈ S, φ x ∈ S) (hioS : ∀ e, io e ∈ S)
    (hD : ∀ x ∈ modSub (io : E →+* R) p, (φ : R →+* R) x ∈ modSub (io : E →+* R) p)
    (hpole : ∀ x, ∃ k, Near (ι : A →+* R) p (ι τ) 0 ((ι τ) ^ k * x))
    (h2 : ∀ x ∈ S, ∀ m, ∃ u ∈ perfSub (φ : R →+* R) (modSub (io : E →+* R) p) hD,
      Near (ι : A →+* R) p (ι τ) m (x - u))
    (hφt : (p : R) ∣ (ι τ) ^ p - φ (ι τ)) (hJ : ∀ x : R, IsUnit (1 + (p : R) * x))
    {H : Type} (Q : H → Prop) (g : H → (R →ₐ[O] R)) (hS : ∀ x, x ∈ S ↔ ∀ h, Q h → g h x = x)
    (hsat : ∀ x, (p : R) * x ∈ S → x ∈ S)
    (sep : ∀ x : R, (∀ k : ℕ, (p : R) ^ k ∣ x) → x = 0)
    (compS : ∀ x : ℕ → R, (∀ i, x i ∈ S) → ∃ y ∈ S, ∀ k : ℕ, ∃ r,
      y - ∑ i ∈ Finset.range k, (p : R) ^ i * x i = (p : R) ^ k * r)
    (compE : ∀ x : ℕ → E, ∃ y, ∀ k : ℕ, ∃ r,
      y - ∑ i ∈ Finset.range k, (p : E) ^ i * x i = (p : E) ^ k * r)
    (hrefl : ∀ e, IsUnit (io e) → IsUnit e)
    (F : Matrix n n R) (hF : ∀ i j, F i j ∈ S) (hu : IsUnit F) :
    ∃ (V : Matrix n n R) (e : Matrix n n E), IsUnit V ∧ (∀ i j, V i j ∈ S) ∧
      F * V.map φ = V * e.map io := by
  obtain ⟨e, V, h1, h2, h3⟩ := conj_io (ι := (ι : A →+* R)) (φ := (φ : R →+* R))
    (io := (io : E →+* R)) (τ := τ) rfl ht hp h3 meet comp hφS hioS hD hpole h2 hφt hJ
    (fun X Y hX hXY i j => (hS _).2 fun h hh => map_eq_of_mul_eq_one
      (g h : R →+* R) (fun i j => (hS _).1 (hX i j) h hh) hXY i j)
    hsat sep compS compE hrefl F hF hu
  exact ⟨V, e, h2, h1, h3⟩
end GlobalTheory.HWL.MatDecompl
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FrobDescent
section Abstract
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R]
end Abstract
end GlobalTheory.FrobDescent
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
namespace GlobalTheory.HWL.MatDecompl
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s} {R : WSer Γ} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (I : WIo R RA RW inclR φR gR πA)
end Generic
end GlobalTheory.HWL.MatDecompl
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
namespace GlobalTheory.HWL.MatDecompl
set_option synthInstance.maxHeartbeats 400000
theorem decompletion : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ (r : ℕ) (F : Matrix (Fin r) (Fin r) (RW LL)), IsUnit F → (∀ i j, FixH AI K (F i j)) → ∃ (V : Matrix (Fin r) (Fin r) (RW LL)) (F' : Matrix (Fin r) (Fin r) R.EE), IsUnit V ∧ (∀ i j, FixH AI K (V i j)) ∧ F * V.map (φRW LL) = V * F'.map I.ioE := by
  intro l _ P AI K s LL h Γ R I hI r F hu hF
  have hl := GlobalTheory.Decompl.FixL.fixSub_ladic l P AI LL {g | g ∈ GK K ∧ P.χQ g = 1}
  obtain ⟨V, e, h1, h2, h3⟩ := conj_io' (inclR LL) l ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] piW AI s) (φRW LL)
    I.ioE (fixSub AI LL {g | g ∈ GK K ∧ P.χQ g = 1})
    (isUnit_pi I)
    (Fact.out : l.Prime).two_le
    (near_φ AI LL s)
    (meet_RW AI LL s)
    (GlobalTheory.Decompl.fixSub_nearPi_complete l P AI LL s _ ((mem_fixSub_iff AI K _).2 (fixH_pi I)))
    hl.2.1
    (fun e => (mem_fixSub_iff AI K _).2 (fixH_io I e))
    (stable_io I l)
    (exists_pole_RW AI LL s)
    (fun x hx => exists_near_perfI h I hI x ((mem_fixSub_iff AI K _).1 hx))
    (dvd_pow_sub Fact.out (frob_pi I (P.PD_p K)))
    (isUnit_one_add_RW LL)
    (· ∈ {g | g ∈ GK K ∧ P.χQ g = 1}) (AI.gRW LL)
    (fun _ => mem_fixSub)
    hl.1
    (GlobalTheory.EtaleExact.sep_RW LL)
    hl.2.2
    (series_EE R (P.PD_p K))
    (GlobalTheory.IoInj.ioE_injective_saturated_inter l P AI K s LL h Γ R I hI).2.1
    F
    (fun i j => (mem_fixSub_iff AI K _).2 (hF i j))
    hu
  exact ⟨V, e, h1, fun i j => (mem_fixSub_iff AI K _).1 (h2 i j), h3⟩
end GlobalTheory.HWL.MatDecompl
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.etalePhiMatrix_decompletion_to_wach : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ (r : ℕ) (F : Matrix (Fin r) (Fin r) (RW LL)), IsUnit F → (∀ i j, FixH AI K (F i j)) → ∃ (V : Matrix (Fin r) (Fin r) (RW LL)) (F' : Matrix (Fin r) (Fin r) R.EE), IsUnit V ∧ (∀ i j, FixH AI K (V i j)) ∧ F * V.map (φRW LL) = V * F'.map I.ioE := by
  first | exact @GlobalTheory.HWL.MatDecompl.decompletion | exact GlobalTheory.HWL.MatDecompl.decompletion | (intros; apply GlobalTheory.HWL.MatDecompl.decompletion <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.EtaleBasis
theorem decomplete {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (hG : Good K s LL) (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R) (hI : IoW I) (r : ℕ)
    (F : Matrix (Fin r) (Fin r) (RW LL)) (hU : IsUnit F)
    (hfix : ∀ i j (g : ↥(GK K)), P.χQ (g : GQ l) = 1 → AI.gRW LL (g : GQ l) (F i j) = F i j) :
    ∃ V F₁ : Matrix (Fin r) (Fin r) (RW LL),
      IsUnit V ∧ (∀ i j (g : ↥(GK K)), P.χQ (g : GQ l) = 1 → AI.gRW LL (g : GQ l) (V i j) = V i j) ∧
      (∀ i j, F₁ i j ∈ Set.range I.ioE) ∧ F * V.map (φRW LL) = V * F₁ := by
  have h0 : ∀ i j, FixH AI K (F i j) := fun i j => (fixH_iff AI K _).mpr (hfix i j)
  have h1 := GlobalTheory.T.etalePhiMatrix_decompletion_to_wach l P AI K s LL hG Γ R I hI r F hU h0
  obtain ⟨V, F', hV, hVf, hE⟩ := h1
  refine ⟨V, F'.map I.ioE, hV, fun i j => (fixH_iff AI K _).mp (hVf i j), ?_, hE⟩
  intro i j
  rw [Matrix.map_apply]
  exact Set.mem_range_self _
end GlobalTheory.EtaleBasis
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.EtaleBasis
theorem exists_etBasis : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), FaithH AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)), ∃ e : Module.Basis (Fin (Module.finrank ↥(OL LL) ↥T.L.T)) (RW LL) (TW (RW LL) T), EtBasis I T e := by
  intro l _ P AI hF K s LL hG Γ R I hI T
  obtain ⟨e, he⟩ := GlobalTheory.T.exists_cyclotomicKernelFixedBasis_wittTensorLattice l P AI hF K LL T
  unfold EtBasis FixBasis
  unfold FixBasis at he
  exact descend_lat T (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l)) (fun g => P.χQ (g : GQ l) = 1)
    (fun g c => frob_comm_gal AI LL (g : GQ l) c) (Set.range I.ioE)
    (decomplete AI K s LL hG Γ R I hI _) e he
end GlobalTheory.EtaleBasis
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
namespace GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
section Sub
variable {S : Subgroup ℤ_[l]ˣ} {s d : ℕ}
theorem norm_Lg_le_of_max (hS : ∀ u : ℤ_[l]ˣ, (l : ℤ_[l]) ^ s ∣ (u : ℤ_[l]) - 1 → u ∈ S)
    (hd0 : d ≠ 0) (hd : ∀ z ∈ S, (∃ k : ℕ, 0 < k ∧ z ^ k = 1) → z ^ d = 1) {a : ℤ_[l]ˣ} (ha : a ∈ S)
    (hmax : ∀ b ∈ S, ‖((b ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1‖ ≤ ‖((a ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1‖)
    {b : ℤ_[l]ˣ} (hb : b ∈ S) : ‖large₂ b‖ ≤ ‖large₂ a‖ := by
  have main : ∀ j : ℕ, 1 ≤ j → (l = 2 → 2 ≤ j) →
      (l : ℤ_[l]) ^ j ∣ ((a ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1 → ‖large₂ b‖ ≤ ‖large₂ a‖ := by
    intro j h1 h2 hj
    rw [← norm_le_iff_dvd] at hj
    have h3 := hmax b hb
    rw [← norm_Lg h1 h2 _ hj, ← norm_Lg h1 h2 _ ((hmax b hb).trans hj), Lg_pow, Lg_pow, norm_mul,
      norm_mul] at h3
    have h4 : 0 < ‖(d : ℚ_[l])‖ := norm_pos_iff.2 (by exact_mod_cast hd0)
    exact le_of_mul_le_mul_left h3 h4
  by_cases h : l = 2
  swap
  · exact main 1 le_rfl (fun h' => absurd h' h) (by rw [pow_one]; exact dvd_pow_sub_one hS hd ha)
  by_cases h4 : (l : ℤ_[l]) ^ 2 ∣ ((a ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1
  · exact main 2 (by norm_num) (fun _ => le_rfl) h4
  have hdv : ∀ u : ℤ_[l]ˣ, (l : ℤ_[l]) ^ 2 ∣ (u : ℤ_[l]) - 1 →
      (l : ℤ_[l]) ^ 2 ∣ ((u ^ d : ℤ_[l]ˣ) : ℤ_[l]) - 1 := by
    intro u hu
    have := sub_dvd_pow_sub_pow (u : ℤ_[l]) 1 d
    rw [one_pow] at this
    exact hu.trans this
  have ha' := (two_adic_cases h a).resolve_left fun h' => h4 (hdv a h')
  by_contra hlt
  rw [not_le] at hlt
  have hna : -a ∈ S := by
    rcases two_adic_cases h b with hb' | hb'
    · exact mem_of_norm_Lg_lt (by norm_num) (fun _ => le_rfl) hS hb hb' ha' (by rwa [Lg_neg])
    · refine mem_of_norm_Lg_lt (by norm_num) (fun _ => le_rfl) hS (S.mul_mem hb ha) ?_ ha' ?_
      · have e : ((b * a : ℤ_[l]ˣ) : ℤ_[l]) - 1 = (((-b : ℤ_[l]ˣ) : ℤ_[l]) - 1) * ((-a : ℤ_[l]ˣ) : ℤ_[l]) +
            (((-a : ℤ_[l]ˣ) : ℤ_[l]) - 1) := by
          simp only [Units.val_mul, Units.val_neg]; ring
        rw [e]
        exact dvd_add (hb'.mul_right _) ha'
      · rw [Lg_neg, Lg_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne']
        exact lt_max_of_lt_left hlt
  have hm1 : (-1 : ℤ_[l]ˣ) ∈ S := by
    have := S.mul_mem hna (S.inv_mem ha)
    rwa [neg_mul, mul_inv_cancel] at this
  have h5 := hd _ hm1 ⟨2, by norm_num, by simp⟩
  have h6 := hdv _ ha'
  rw [neg_pow, h5, one_mul] at h6
  exact h4 h6
end Sub
end GlobalTheory.HWL.Coord
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
namespace GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
set_option maxHeartbeats 1600000
theorem exists_gamma_coordinates : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ Γ : GamS P K s LL, (∃ lam : ↥Γ.GKs →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ Γ.resΓ (g : ↥(GK K)) = 1) ∧ (∀ g, lam g = Multiplicative.ofAdd 1 ↔ Γ.resΓ (g : ↥(GK K)) = Γ.gam) ∧ (∃ g, lam g = Multiplicative.ofAdd 1) ∧ IsClosed (Γ.GKs : Set ↥(GK K))) ∧ ∃ lam : ↥(GK K) →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ Γ.resΓ g ∈ Γ.DelF) ∧ (∀ g, Γ.resΓ g = Γ.gamK → lam g = Multiplicative.ofAdd 1) := by
  intro l hl P K s LL hg Γ
  obtain ⟨hs1, hs2, hK, -⟩ := hg
  obtain ⟨χ₀, hχ₀, hc₀, hon⟩ := GlobalTheory.Cyc.exists_integral_cyclotomicChar l P
  let χ : ↥(GK K) →* ℤ_[l]ˣ := χ₀.comp (GK K).subtype
  have hc : Continuous χ := hc₀.comp continuous_subtype_val
  have hPD : ∀ g, ((P.PD K).χ g : ℚ_[l]) = ((χ g : ℤ_[l]) : ℚ_[l]) := fun g => by
    rw [P.PD_χ]; exact (hχ₀ _).symm
  have hres : ∀ g, algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ (Γ.resΓ g) : ↥(OL LL)) =
      algebraMap ℚ_[l] ↥LL.1 ((χ g : ℤ_[l]) : ℚ_[l]) := fun g => by rw [Γ.χΓ_res, hPD]
  have hker : ∀ g, Γ.resΓ g = 1 ↔ χ g = 1 := by
    intro g
    constructor
    · intro h
      have := hres g
      rw [h, Γ.χΓ.map_one, Units.val_one, RingHom.map_one, eq_comm,
        map_eq_one_iff _ (algebraMap ℚ_[l] ↥LL.1).injective] at this
      exact Units.ext (Subtype.ext this)
    · intro h
      have := hres g
      rw [h, Units.val_one, PadicInt.coe_one, RingHom.map_one] at this
      refine Γ.χΓ_inj (Eq.trans ?_ Γ.χΓ.map_one.symm)
      exact Units.ext (Subtype.ext this)
  have heq : ∀ g g', Γ.resΓ g = Γ.resΓ g' ↔ χ g = χ g' := by
    intro g g'
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hker, map_mul, map_inv, mul_inv_eq_one]
  have hs : ((s : ℕ) : WithTop ℚ) = (((s : ℤ) : ℚ) : WithTop ℚ) := by simp
  have hmem : ∀ g, g ∈ Γ.GKs ↔ ‖(χ g : ℤ_[l]) - 1‖ ≤ (l : ℝ) ^ (-(s : ℤ)) := by
    intro g
    rw [Γ.GKs_def, hPD, ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub, hs, le_v_iff]
    rfl
  obtain ⟨g₀, hg₀⟩ := Γ.resΓ_onto Γ.gam
  have hn₀ : ‖(χ g₀ : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ)) := by
    have := Γ.gam_gen
    rw [← hg₀, hres, ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub, hs, v_eq_iff] at this
    exact this
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.out.pos
  have hL₀ : large₂ (χ g₀) ≠ 0 := by
    rw [← norm_pos_iff, norm_Lg hs1 hs2 _ hn₀.le, hn₀]
    positivity
  have hz : ∀ g ∈ Γ.GKs, large₂ (χ g) = 0 ↔ Γ.resΓ g = 1 := by
    intro g hg
    rw [hker, ← norm_eq_zero, norm_Lg hs1 hs2 _ ((hmem g).1 hg), norm_eq_zero, sub_eq_zero,
      Units.val_eq_one]
  have hm₀ : g₀ ∈ Γ.GKs := (hmem g₀).2 hn₀.le
  have hΔ : ∀ g, Γ.resΓ g ∈ Γ.DelF ↔ ∃ k : ℕ, 0 < k ∧ χ g ^ k = 1 := by
    intro g
    simp only [Γ.DelF_def, ← map_pow, hker]
  refine ⟨?_, ?_⟩
  · obtain ⟨lam, h1, h2, h3⟩ := exists_coord (χ.comp Γ.GKs.subtype) (hc.comp continuous_subtype_val)
      ⟨g₀, hm₀⟩ hL₀ (fun g => by
        change ‖large₂ (χ g)‖ ≤ ‖large₂ (χ g₀)‖
        rw [norm_Lg hs1 hs2 _ hn₀.le, hn₀, norm_Lg hs1 hs2 _ ((hmem g).1 g.2)]
        exact (hmem g).1 g.2)
    refine ⟨lam, h1, fun g => (h2 g).trans (hz g g.2), fun g => (h3 g).trans ?_,
      ⟨⟨g₀, hm₀⟩, (h3 _).2 rfl⟩, ?_⟩
    · change large₂ (χ g) = large₂ (χ g₀) ↔ _
      have := hz _ (Γ.GKs.mul_mem g.2 (Γ.GKs.inv_mem hm₀))
      rwa [map_mul, map_inv, Lg_mul, Lg_inv, map_mul, map_inv, mul_inv_eq_one, hg₀,
        ← sub_eq_add_neg, sub_eq_zero] at this
    · have e : (Γ.GKs : Set ↥(GK K)) = {g | ‖(χ g : ℤ_[l]) - 1‖ ≤ (l : ℝ) ^ (-(s : ℤ))} :=
        Set.ext hmem
      rw [e]
      exact isClosed_le (((Units.continuous_val (M := ℤ_[l])).comp hc).sub continuous_const).norm
        continuous_const
  · obtain ⟨g₁, hg₁⟩ := Γ.resΓ_onto Γ.gamK
    have hcard : Γ.DelF.card = Nat.card (CommGroup.torsion Γ.Gam) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rw [Γ.DelF_def, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    have hle : ∀ g, ‖large₂ (χ g)‖ ≤ ‖large₂ (χ g₁)‖ := by
      intro g
      refine norm_Lg_le_of_max (S := χ.range) (s := s) (d := Γ.DelF.card) ?_ ?_ ?_ ⟨g₁, rfl⟩ ?_
        ⟨g, rfl⟩
      · intro u hu
        obtain ⟨g, hg, h⟩ := hon K s hK u hu
        exact ⟨⟨g, hg⟩, h⟩
      · exact Finset.card_ne_zero_of_mem ((Γ.DelF_def 1).2 ⟨1, one_pos, one_pow _⟩)
      · rintro _ ⟨g, rfl⟩ hz
        have h1 := (Γ.DelF_def _).1 ((hΔ g).2 hz)
        rw [← isOfFinOrder_iff_pow_eq_one, ← CommGroup.mem_torsion] at h1
        rw [← map_pow, ← hker, map_pow, hcard]
        exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h1⟩ : CommGroup.torsion Γ.Gam)))
      · rintro _ ⟨g, rfl⟩
        have := Γ.gamK_gen (Γ.resΓ g)
        rw [← hg₁, map_pow, map_pow, hres, hres, ← map_pow, ← map_pow,
          ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub, ← map_sub] at this
        exact norm_le_of_v_le P LL this
    have hL₁ : large₂ (χ g₁) ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hL₀).trans_le (hle g₀))
    obtain ⟨lam, h1, h2, h3⟩ := exists_coord χ hc g₁ hL₁ hle
    refine ⟨lam, h1, fun g => ?_, fun g hg => ?_⟩
    · rw [h2, hΔ, Lg_eq_zero_iff]
    · rw [h3, (heq g g₁).1 (hg.trans hg₁.symm)]
end GlobalTheory.HWL.Coord
end
end
section
noncomputable section
namespace GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
theorem chi_gam_pow_ne_one {l : ℕ} [Fact l.Prime] {P : LocPrime l} {K : FinExt l} {s : ℕ} {LL : FinExt l}
    (hG : Good K s LL) (Γ : GamS P K s LL) (k : ℕ) (hk : 0 < k) :
    algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ Γ.gam : ↥(OL LL)) ^ k ≠ 1 := by
  intro h
  obtain ⟨⟨lam, -, h1, h2, ⟨g, hg⟩, -⟩, -⟩ := GlobalTheory.HWL.Coord.exists_gamma_coordinates l P K s LL hG Γ
  have h3 : Γ.gam ^ k = 1 := by
    apply Γ.χΓ_inj
    rw [map_pow, map_one]
    apply Units.ext
    apply Subtype.ext
    simpa using h
  have h4 : lam (g ^ k) = 1 := by
    rw [h1, Subgroup.coe_pow, map_pow, (h2 g).mp hg, h3]
  rw [map_pow, hg, ← ofAdd_nsmul, ofAdd_eq_one] at h4
  simp at h4
  omega
end GlobalTheory.HWL.Cmp
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL.BanachModel
set_option maxHeartbeats 2000000
theorem exists_banach_model : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (LL : FinExt l) (β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B), IsBeta AI β → ∃ (N : Type) (_ : NormedCommRing N) (_ : CompleteSpace N) (c : ↥LL.1 →+* N) (b : RA LL →+* N) (κ : N →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B) (φ : N →+* N) (γ : GQ l → (N →+* N)) (t : N), ((∀ y, κ (b y) = β y) ∧ (∀ o w, φ (b (o ⊗ₜ[ℤ_[l]] w)) = b (o ⊗ₜ[ℤ_[l]] WittVector.frobenius w)) ∧ (∀ x, κ (φ x) = Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) P.φB (κ x)) ∧ (∀ g o w, γ g (b (o ⊗ₜ[ℤ_[l]] w)) = b (o ⊗ₜ[ℤ_[l]] AI.actW g w)) ∧ (∀ g x, κ (γ g x) = Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) (P.actQ g).toAlgHom (κ x)) ∧ κ t = (1 : ↥LL.1) ⊗ₜ[ℚ_[l]] P.tB) ∧ (∃ C : ℝ, ∀ x : ↥LL.1, ‖c x‖ ≤ C * ‖x‖) ∧ (∀ y, ‖b y‖ ≤ 1) ∧ (∀ o : ↥(OL LL), b (o ⊗ₜ[ℤ_[l]] (1 : Ainf l)) = c (o : ↥LL.1)) ∧ (∀ x, κ (c x) = x ⊗ₜ[ℚ_[l]] (1 : P.R.B)) ∧ (Continuous φ ∧ ∀ x, φ (c x) = c x) ∧ (∀ g, Continuous (γ g) ∧ ∀ x, γ g (c x) = c x) ∧ (∀ s : ℕ, ∃ C r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k : ℕ, ‖b ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1)) ^ k‖ ≤ C * r ^ k) ∧ Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, c (PowerSeries.coeff k (logS LL)) * b ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] AI.μ) ^ k) Filter.atTop (nhds t) ∧ ∀ (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR) (m : ℕ), IsClosed {x : N | Algebra.TensorProduct.productMap ι P.ιB (κ x) ∈ GlobalTheory.ExpImage.FilB P (m : ℤ)} := by
  intro l _ P AI T LL β hβ
  have hp : 2 ≤ l := (Fact.out : l.Prime).two_le
  obtain ⟨A, iA, b, κ, φ, γ, t, hG, ⟨h1, h2, h3, h4, h5, h6⟩, hnil, hlog, hbd⟩ :=
    GlobalTheory.T.exists_coeffTensorAcris_with_frobenius_galois l P AI T LL β hβ
  obtain ⟨N, iN, cN, aN, hloc, hn, hm⟩ := GlobalTheory.AwayNorm.exists_normed_away l A hp hG
  haveI := away_OL LL
  have uN : IsUnit (l : N) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := N) (l : A)
    rwa [map_natCast] at this
  have uB : IsUnit (l : ↥LL.1 ⊗[ℚ_[l]] P.R.B) := by
    have : IsUnit (l : ℚ_[l]) := (Nat.cast_ne_zero.mpr (by omega)).isUnit
    have := this.map (algebraMap ℚ_[l] (↥LL.1 ⊗[ℚ_[l]] P.R.B))
    rwa [map_natCast] at this
  obtain ⟨κ', hκ⟩ := exists_ext (p := l) (N := N) κ uB
  obtain ⟨φ', hφ⟩ := exists_ext (p := l) (N := N) ((algebraMap A N).comp φ) uN
  choose γ' hγ using fun g => exists_ext (p := l) (N := N) ((algebraMap A N).comp (γ g)) uN
  obtain ⟨c, hc⟩ := exists_ext (p := l) (N := ↥LL.1) ((algebraMap A N).comp (b.comp
    (Algebra.TensorProduct.includeLeftRingHom : ↥(OL LL) →+* ↥(OL LL) ⊗[ℤ_[l]] Ainf l))) uN
  have hc' : ∀ o : ↥(OL LL), c (algebraMap ↥(OL LL) ↥LL.1 o) =
      algebraMap A N (b (o ⊗ₜ[ℤ_[l]] (1 : Ainf l))) := hc
  have hφ' : ∀ y, φ' (algebraMap A N y) = algebraMap A N (φ y) := hφ
  have hγ' : ∀ g y, γ' g (algebraMap A N y) = algebraMap A N (γ g y) := hγ
  have hone : ∀ y : A, ‖algebraMap A N y‖ ≤ 1 := fun y => by
    simpa using (hn (algebraMap A N y) 0).mpr ⟨y, by simp⟩
  refine ⟨N, iN, cN, c, (algebraMap A N).comp b, κ', φ', γ', algebraMap A N t,
    ⟨fun y => ?_, fun o w => ?_, fun x => ?_, fun g o w => ?_, fun g x => ?_, ?_⟩,
    ⟨l, bounded hp (norm_l LL) hm c fun x hx => ?_⟩, fun y => hone _, fun o => (hc' o).symm, fun x => ?_,
    ⟨continuous_of_alg hp hn φ' φ hφ', fun x => ?_⟩,
    fun g => ⟨continuous_of_alg hp hn (γ' g) (γ g) (hγ' g), fun x => ?_⟩, fun s => ?_, ?_, fun ι m => ?_⟩
  · rw [RingHom.comp_apply, hκ, h1]
  · rw [RingHom.comp_apply, RingHom.comp_apply, hφ', h2]
  · refine ext_away (p := l) (A := A) (κ'.comp φ')
      ((Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) P.φB).toRingHom.comp κ') (fun y => ?_) x
    rw [RingHom.comp_apply, RingHom.comp_apply, hφ', hκ, hκ, h3]
    rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, hγ', h4]
  · refine ext_away (p := l) (A := A) (κ'.comp (γ' g))
      ((Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) (P.actQ g).toAlgHom).toRingHom.comp κ')
      (fun y => ?_) x
    rw [RingHom.comp_apply, RingHom.comp_apply, hγ', hκ, hκ, h5]
    rfl
  · rw [hκ, h6]
  · have := hc' ⟨x, (GlobalTheory.Per.Val.mem_OL_iff LL x).mpr hx⟩
    exact (congrArg norm this).trans_le (hone _)
  · refine ext_away (p := l) (A := ↥(OL LL)) (κ'.comp c)
      (Algebra.TensorProduct.includeLeftRingHom : ↥LL.1 →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B) (fun o => ?_) x
    rw [RingHom.comp_apply, hc', hκ, h1, hβ, map_one]
    rfl
  · refine ext_away (p := l) (A := ↥(OL LL)) (φ'.comp c) c (fun o => ?_) x
    rw [RingHom.comp_apply, hc', hφ', h2, map_one]
  · refine ext_away (p := l) (A := ↥(OL LL)) ((γ' g).comp c) c (fun o => ?_) x
    rw [RingHom.comp_apply, hc', hγ', h4, map_one]
  · obtain ⟨d, hd, hdv⟩ := hnil s
    exact pow_decay hp hn _ d hd hdv
  · simp only [logS, PowerSeries.coeff_mk]
    exact log_tendsto hp hn c _ t hlog
  · obtain ⟨C, hC⟩ := hbd ι m
    refine closed_of_lat hp hn ((Algebra.TensorProduct.productMap ι P.ιB).toRingHom.comp κ')
      (GlobalTheory.ExpImage.FilB P (m : ℤ)) (fun n => GlobalTheory.ExpImage.Lat AI m n)
      (fun n b hb => GlobalTheory.ExpImage.FilB_le_Lat AI hb)
      (fun b hb => GlobalTheory.ExpImage.mem_FilB_of_forall_Lat l P AI T m b hb)
      (fun n b hb => (GlobalTheory.ExpImage.pow_mul_mem_Lat_iff AI (n := 0)).mpr hb) C fun y => ?_
    rw [RingHom.comp_apply, hκ]
    exact hC y
end GlobalTheory.HWL.BanachModel
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_banachModel_tensor_Acris : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (LL : FinExt l) (β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B), IsBeta AI β → ∃ (N : Type) (_ : NormedCommRing N) (_ : CompleteSpace N) (c : ↥LL.1 →+* N) (b : RA LL →+* N) (κ : N →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B) (φ : N →+* N) (γ : GQ l → (N →+* N)) (t : N), ((∀ y, κ (b y) = β y) ∧ (∀ o w, φ (b (o ⊗ₜ[ℤ_[l]] w)) = b (o ⊗ₜ[ℤ_[l]] WittVector.frobenius w)) ∧ (∀ x, κ (φ x) = Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) P.φB (κ x)) ∧ (∀ g o w, γ g (b (o ⊗ₜ[ℤ_[l]] w)) = b (o ⊗ₜ[ℤ_[l]] AI.actW g w)) ∧ (∀ g x, κ (γ g x) = Algebra.TensorProduct.map (AlgHom.id ℚ_[l] ↥LL.1) (P.actQ g).toAlgHom (κ x)) ∧ κ t = (1 : ↥LL.1) ⊗ₜ[ℚ_[l]] P.tB) ∧ (∃ C : ℝ, ∀ x : ↥LL.1, ‖c x‖ ≤ C * ‖x‖) ∧ (∀ y, ‖b y‖ ≤ 1) ∧ (∀ o : ↥(OL LL), b (o ⊗ₜ[ℤ_[l]] (1 : Ainf l)) = c (o : ↥LL.1)) ∧ (∀ x, κ (c x) = x ⊗ₜ[ℚ_[l]] (1 : P.R.B)) ∧ (Continuous φ ∧ ∀ x, φ (c x) = c x) ∧ (∀ g, Continuous (γ g) ∧ ∀ x, γ g (c x) = c x) ∧ (∀ s : ℕ, ∃ C r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k : ℕ, ‖b ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1)) ^ k‖ ≤ C * r ^ k) ∧ Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, c (PowerSeries.coeff k (logS LL)) * b ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] AI.μ) ^ k) Filter.atTop (nhds t) ∧ ∀ (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR) (m : ℕ), IsClosed {x : N | Algebra.TensorProduct.productMap ι P.ιB (κ x) ∈ GlobalTheory.ExpImage.FilB P (m : ℤ)} := by
  first | exact @GlobalTheory.HWL.BanachModel.exists_banach_model | exact GlobalTheory.HWL.BanachModel.exists_banach_model | (intros; apply GlobalTheory.HWL.BanachModel.exists_banach_model <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.EvalIdem
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {LL : FinExt l}
set_option maxHeartbeats 800000
theorem component_const : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B, IsBeta AI β → ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR), (∀ c : ↥(K0 K), ι (Γ.emb i c) = algebraMap ↥(K0 K) P.R.BdR c) → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), Algebra.TensorProduct.productMap ι P.ιB (β (I.io (fun j => PowerSeries.C (o j)))) = ι (o i : ↥LL.1) := by
  intro l _ P AI T K s LL hG Γ R I hI β hβ i ι hι o
  obtain ⟨-, -, hu⟩ := GlobalTheory.T.unramifiedIntegers_tensor_eq_letterwise_product_Ainf l P K s LL hG Γ.emb Γ.emb_bij
  refine const_eq
    (fun a => ∃ (c : ↥(K0 K)) (m : ℕ), 0 < m ∧ ¬ l ∣ m ∧ (c : Om l) ^ m = 1 ∧
      ∀ j, ((a j : ↥(OL LL)) : ↥LL.1) = Γ.emb j c)
    (fun S _ _ f f' h => hu S f f' fun c m hm hl hc a ha => h a ⟨c, m, hm, hl, hc, ha⟩) I.io
    ((Algebra.TensorProduct.productMap ι P.ιB).toRingHom.comp β)
    (ι.toRingHom.comp (algebraMap ↥(OL LL) ↥LL.1)) i (component_algebraMap hβ ι) ?_ o
  rintro a ⟨c, m, hm, hl, hc, ha⟩
  obtain ⟨xb, hxb⟩ := GlobalTheory.MemLoc.exists_isTiltOf (c : Om l) m hm hl hc
  have h1 := component_teich hβ ι c m hm hl hc xb hxb
  rw [← hI c m hm hl hc xb hxb a ha, ← hι, ← ha] at h1
  exact h1
end GlobalTheory.EvalIdem
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.productMap_tensorAinfToBcris_wachInclusion_constants : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B, IsBeta AI β → ∀ (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR), (∀ c : ↥(K0 K), ι (Γ.emb i c) = algebraMap ↥(K0 K) P.R.BdR c) → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), Algebra.TensorProduct.productMap ι P.ιB (β (I.io (fun j => PowerSeries.C (o j)))) = ι (o i : ↥LL.1) := by
  first | exact @GlobalTheory.EvalIdem.component_const | exact GlobalTheory.EvalIdem.component_const | (intros; apply GlobalTheory.EvalIdem.component_const <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL.BanachEval
open PowerSeries Filter GlobalTheory.HWL.Disc
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
theorem exists_eval : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B, IsBeta AI β → ∃ J, IsEval I β J := by
  intro l _ P AI T K s LL hG Γ R I hW β hβ
  obtain ⟨N, _, _, c, b, κ, φ, γ, t, ⟨hκb, hφb, hκφ, hγb, hκγ, hκt⟩, hc, hb, hbo, hκc, ⟨hφ, hφc⟩, hγ, hs, hlog, hcl⟩ :=
    GlobalTheory.T.exists_banachModel_tensor_Acris l P AI T LL β hβ
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨by
    haveI := (P.PD K).finK₀
    exact Module.finrank_pos.ne'⟩
  let μ : ℕ → N := fun s => b ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1))
  have hμ : ∀ s, Small (μ s) := hs
  have hc' : Bdd c := hc
  let f : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)) →+* N := b.comp I.io.toRingHom
  have hf : ∀ a, f a = b (I.io a) := fun _ => rfl
  have hfπ : f letπ = μ s := congrArg b I.io_π
  have hint : ∀ a, ev c (μ s) (map (algebraMap ↥(OL LL) ↥LL.1) a) = f (fun _ => a) := fun a =>
    ev_map (algebraMap ↥(OL LL) ↥LL.1) (hμ s) hc' (f.comp (Pi.constRingHom _ _))
      (fun o => (congrArg b (I.io.commutes o)).trans (by exact hbo o)) hfπ (fun _ => hb _) a (sc_map a)
  have hfφ : ∀ a, f (letφ R.φ₀ a) = φ (f a) := (GlobalTheory.T.wachInclusionLayer_io_commutes_frobenius_galois l P AI K s LL Γ R I N b (φ.comp b)).1 hφb
  have hfγ : ∀ (g : ↥(GK K)) a, f (letγ (R.γ₀ (Γ.resΓ g)) a) = γ g (f a) := fun g =>
    (GlobalTheory.T.wachInclusionLayer_io_commutes_frobenius_galois l P AI K s LL Γ R I N b ((γ g).comp b)).2 g (hγb g)
  have hsub : ∀ (ψ : N →+* N) (y : (↥(OL LL))⟦X⟧), Continuous ψ → (∀ x, ψ (c x) = c x) → constantCoeff y = 0 →
      f (fun _ => y) = ψ (μ s) → ∀ a, Conv a →
      ev c (μ s) (subst (map (algebraMap ↥(OL LL) ↥LL.1) y) a) = ψ (ev c (μ s) a) := by
    intro ψ y h1 h2 h3 h4 a ha
    have ha' := (conv_iff_sc a).1 ha
    have h5 := hasSum_subst hc' (hμ s) (y := map (algebraMap ↥(OL LL) ↥LL.1) y)
      (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h3, map_zero])
      (fun k => by simpa using norm_integer_le_one (coeff k y)) ha'
    rw [hint, h4] at h5
    exact h5.unique (hasSum_map hc' (hμ s) ha' ψ h1 h2)
  refine ⟨fun a => κ (∑ i, f (letE i) * ev c (μ s) (a i)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a a' ha ha'
    rw [← map_add, ← Finset.sum_add_distrib]
    refine congrArg κ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.add_apply, ev_add hc' (hμ s) ((conv_iff_sc _).1 (ha i)) ((conv_iff_sc _).1 (ha' i)), mul_add]
  · intro a a' ha ha'
    rw [← map_mul, ← sum_letE_mul]
    refine congrArg κ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.mul_apply, ev_mul hc' (hμ s) ((conv_iff_sc _).1 (ha i)) ((conv_iff_sc _).1 (ha' i))]
  · intro x a ha
    have e : algebraMap ↥LL.1 (↥LL.1 ⊗[ℚ_[l]] P.R.B) x = κ (c x) := (hκc x).symm
    rw [Algebra.smul_def x (κ _), e, ← map_mul, Finset.mul_sum]
    refine congrArg κ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.smul_apply, ev_C_mul hc' (hμ s) x ((conv_iff_sc _).1 (ha i)), mul_left_comm]
  · intro a
    rw [← hκb, ← hf, ← sum_letE_const f a]
    exact congrArg κ (Finset.sum_congr rfl fun i _ => congrArg _ (hint (a i)))
  · intro a ha
    have hy : R.φ₀ X = (1 + X) ^ l - 1 := by rw [R.φ₀_X, R.q₀_def, P.PD_p]
    have hy' : ((1 + X) ^ l - 1 : (↥LL.1)⟦X⟧) = map (algebraMap ↥(OL LL) ↥LL.1) (R.φ₀ X) := by
      simp [hy]
    rw [← hκφ, map_sum φ, ← Equiv.sum_comp (Equiv.subRight (1 : ZMod _))
      (fun i => φ (f (letE i) * ev c (μ s) (a i)))]
    refine congrArg κ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Equiv.subRight_apply, map_mul, ← hfφ, letφ_letE, hy',
      hsub φ _ hφ hφc (by simp [hy]) (hfπ ▸ hfφ letπ) _ (ha _)]
  · intro g a ha
    rw [← hκγ, map_sum (γ g)]
    refine congrArg κ (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, ← hfγ, letγ_letE,
      hsub (γ g) _ (hγ g).1 (hγ g).2 (R.γ₀_X _).1 (hfπ ▸ hfγ g letπ) _ (ha _)]
  · rw [← Finset.sum_mul, sum_letE, one_mul]
    have key : ∀ k : ℕ, κ (ev c (μ k) (logS LL)) = (1 : ↥LL.1) ⊗ₜ[ℚ_[l]] ((((l : ℚ_[l]) ^ k)⁻¹) • P.tB) := by
      intro k
      induction k with
      | zero =>
        rw [tendsto_nhds_unique (hasSum_ev hc' (hμ 0) (sc_log LL)).tendsto_sum_nat hlog, hκt]
        simp
      | succ k ih =>
        have h1 := hasSum_map hc' (hμ (k + 1)) (sc_log LL) φ hφ hφc
        have h2 : φ (μ (k + 1)) = μ k := (hφb _ _).trans (by rw [frob_root])
        rw [h2] at h1
        apply frob_injective T LL
        have hl : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
        rw [← hκφ, h1.unique (hasSum_ev hc' (hμ k) (sc_log LL)), ih, Algebra.TensorProduct.map_tmul, map_smul,
          crisFrobenius_periodT_eq_prime_smul P K, smul_smul, map_one, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hl, mul_one]
    exact key s
  · intro i ζ ι hι hζ a ha e he m
    let π : N →+* P.R.BdR := (Algebra.TensorProduct.productMap ι P.ιB).toRingHom.comp κ
    have hπ : ∀ x, π x = Algebra.TensorProduct.productMap ι P.ιB (κ x) := fun _ => rfl
    have hπc : ∀ x, π (c x) = ι x := fun x => by rw [hπ, hκc]; simp
    have hπE : ∀ j, π (f (letE j)) = if i = j then 1 else 0 := fun j => by
      have h := GlobalTheory.T.productMap_tensorAinfToBcris_wachInclusion_constants l P AI T K s LL hG Γ R I hW β hβ i ι hι (Pi.single j 1)
      have e1 : (fun k => C ((Pi.single j 1 : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL)) k)) =
          (letE j : LetA ↥(OL LL) _) := by
        ext1 k
        by_cases h : k = j <;> simp [letE, h]
      rw [e1] at h
      rw [hπ, hf, hκb, h]
      by_cases h : i = j <;> simp [h]
    have hπμ : π (μ s) = P.ιB (AI.ιA (WittVector.teichmuller l (AI.εroot s) - 1)) := by
      rw [hπ, hκb, hβ]
      simp
    let τ : N := c (algebraMap ℚ_[l] ↥LL.1 ((l : ℚ_[l]) ^ s)⁻¹) * t
    have hπτ : π τ = (((l : ℚ_[l]) ^ s)⁻¹) • P.ιB P.tB := by
      rw [map_mul, hπc, AlgHom.commutes, hπ, hκt, Algebra.smul_def]
      simp
    have hev : ∀ x : ℕ → ↥LL.1, π (∑ k ∈ Finset.range m, c (x k) * τ ^ k) =
        ∑ k ∈ Finset.range m, ι (x k) * ((((l : ℚ_[l]) ^ s)⁻¹) • P.ιB P.tB) ^ k := fun x => by
      simp only [map_sum, map_mul π, map_pow π, hπc, hπτ]
    have hlim : Tendsto (fun M : ℕ => Polynomial.eval₂ c (μ s) (trunc M (a i)) - ∑ k ∈ Finset.range m,
        c (coeff k (Polynomial.aeval (C ζ * exp ↥LL.1 - 1) (trunc M (a i)))) * τ ^ k) atTop
        (nhds (ev c (μ s) (a i) - ∑ k ∈ Finset.range m, c (coeff k e) * τ ^ k)) := by
      refine (tendsto_ev hc' (hμ s) ((conv_iff_sc _).1 (ha i))).sub (tendsto_finset_sum _ fun k _ => ?_)
      exact ((hc'.continuous.tendsto _).comp (tendsto_subtype_rng.2 (he k))).mul_const _
    have hmem := (hcl ι m).mem_of_tendsto hlim (Eventually.of_forall fun M => by
      have h := GlobalTheory.T.polynomial_teichmullerRoot_taylor_modFil l P AI T LL s ζ ι hζ (trunc M (a i)) m
      rw [Set.mem_setOf_eq, ← hπ, map_sub, hev, Polynomial.hom_eval₂, hπμ, show π.comp c = (ι : ↥LL.1 →+* P.R.BdR) from RingHom.ext hπc]
      exact h)
    rw [Set.mem_setOf_eq, ← hπ, map_sub, hev] at hmem
    have e2 : π (∑ j, f (letE j) * ev c (μ s) (a j)) = π (ev c (μ s) (a i)) := by
      simp [map_sum, map_mul π, hπE]
    rw [← hπ, e2]
    exact (Set.ext_iff.1 (P.PD_Fil _ K m) _).1 hmem
end GlobalTheory.HWL.BanachEval
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_evaluation_convergent_series_Bcris : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∀ β : RA LL →+* ↥LL.1 ⊗[ℚ_[l]] P.R.B, IsBeta AI β → ∃ J, IsEval I β J := by
  first | exact @GlobalTheory.HWL.BanachEval.exists_eval | exact GlobalTheory.HWL.BanachEval.exists_eval | (intros; apply GlobalTheory.HWL.BanachEval.exists_eval <;> assumption)
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
set_option maxHeartbeats 1000000
theorem letterwise (s r n m m' : ℕ) [NeZero n] (hs : 1 ≤ s) (h2 : l = 2 → 2 ≤ s) {I : Type} [CommGroup I]
    (c : I → ℤ_[l]ˣ) (i₀ : I) (hu : ‖(c i₀ : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ))) (Q : LetA ↥(OL LL) n)
    (hQ : ∀ k, Q k = QQ l ↥(OL LL) s) (Gm : I → Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n))
    (Pm Pm' : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n))
    (hmul : ∀ g h, Gm (g * h) = Gm g * (Gm h).map (letγ (act l ↥(OL LL) (c g))))
    (h0 : ∀ g i j k, constantCoeff (Gm g i j k) = if i = j then 1 else 0)
    (hP : Pm * Pm' = Q ^ m' • (1 : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) n)))
    (hGP : (letγ (act l ↥(OL LL) (c i₀)) Q ^ m) • (Pm * (Gm i₀).map (letφ (phi l ↥(OL LL)))) =
      (Q ^ m) • (Gm i₀ * Pm.map (letγ (act l ↥(OL LL) (c i₀))))) :
    ∃ (U V : Matrix (Fin r) (Fin r) (LetA ↥LL.1 n)), U * V = 1 ∧
      (∀ i j k, constantCoeff (U i j k) = if i = j then 1 else 0) ∧
      (∀ i j k, Conv (logS LL ^ (m + m') * U i j k) ∧ Conv (logS LL ^ (m + m') * V i j k)) ∧
      (∀ g, (Gm g).map toLL * U.map (fun a k => act l ↥LL.1 (c g) (a k)) = U) ∧
      ∃ Cm : Matrix (Fin r) (Fin r) (ZMod n → ↥LL.1),
        Pm.map toLL * U.map (fun a k => phi l ↥LL.1 (a (k - 1))) =
          (toLL Q ^ m) • (U * Cm.map (fun c k => C (c k))) := by
  have hG0 : ∀ g k, ((Gm g).map (· k)).map constantCoeff = 1 := fun g k => by
    ext1 i j; rw [Matrix.map_apply, Matrix.map_apply, h0, Matrix.one_apply]
  obtain ⟨e1, e2, e3⟩ := to_letters s r n m m' (fun g => (c g : ℤ_[l])) i₀ Q hQ Gm Pm Pm' hmul hP hGP
  choose U V hUV hU0 hGU hU hconv using fun k =>
    exists_invariant_basis l LL s r (c i₀) hs h2 hu ((Gm i₀).map (· k)) (hG0 i₀ k)
  obtain ⟨hinv, A, B, hA, hB, hV⟩ := letter_formal (L := ↥LL.1) s r n m m' hs
    (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) (fun g => (c g : ℤ_[l])) i₀
    (fun g k => (Gm g).map (· k)) (fun k => Pm.map (· k)) (fun k => Pm'.map (· k)) hG0 e1 e2 e3 U V hUV hU0 hGU hU
  obtain ⟨τ, hτ⟩ := exists_logS_div (LL := LL) s
  have hρ : (0 : ℝ) < (l : ℝ) ^ (-((s : ℝ) + 1 / ((l : ℝ) - 1))) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) _
  have c1 := GlobalTheory.T.cyclotomicFrobenius_system_continuation_open_disc l LL s r n (m + m') hs _ τ logS_const logS_deriv hτ U _ B _ hρ hB
    (fun k i j => (hconv k i j).1)
  have c2 := GlobalTheory.T.cyclotomicFrobenius_system_continuation_open_disc l LL s r n (m + m') hs _ τ logS_const logS_deriv hτ (fun k => (V k).transpose)
    _ (fun k => (A k).transpose) _ hρ hV (fun k i j => (hconv k j i).2)
  refine ⟨Matrix.of fun i j k => U k i j, Matrix.of fun i j k => V k i j, ?_, fun i j k => ?_,
    fun i j k => ?_, fun g => ?_, Matrix.of fun i j k => A k i j, ?_⟩
  · ext1 i j
    funext k
    rw [mul_letter]
    exact (congrFun (congrFun (hUV k) i) j).trans (one_letter i j k)
  · exact (congrFun (congrFun (hU0 k) i) j).trans Matrix.one_apply
  · rw [← hτ, mul_pow, mul_assoc, mul_assoc]
    exact ⟨conv_XX_pow_mul s _ (c1 k i j), conv_XX_pow_mul s _ (c2 k j i)⟩
  · ext1 i j
    funext k
    rw [mul_letter]
    exact congrFun (congrFun (hinv g k) i) j
  · ext1 i j
    funext k
    rw [Matrix.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, mul_letter, mul_letter, toLL, hQ, map_QQ]
    exact congrFun (congrFun (hA k) i) j
end GlobalTheory.HWL.InvCont
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
namespace GlobalTheory.HWL
open InvCont
set_option maxHeartbeats 1000000
theorem exists_invariant_basis_conv : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ), ∀ (r m m' : ℕ) (Gm : Γ.Gam → Matrix (Fin r) (Fin r) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) (Pm Pm' : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))), (∀ g h, Gm (g * h) = Gm g * (Gm h).map (letγ (R.γ₀ g))) → (∀ g i j k, PowerSeries.constantCoeff (Gm g i j k) = if i = j then 1 else 0) → Pm * Pm' = (R.Q ^ m') • (1 : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) → (∀ g, (letγ (R.γ₀ g) R.Q ^ m) • (Pm * (Gm g).map (letφ R.φ₀)) = (R.Q ^ m) • (Gm g * Pm.map (letγ (R.γ₀ g)))) → ∃ (U V : Matrix (Fin r) (Fin r) (LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)))) (w : ℕ), U * V = 1 ∧ (∀ i j k, PowerSeries.constantCoeff (U i j k) = if i = j then 1 else 0) ∧ (∀ i j k, Conv (logS LL ^ w * U i j k) ∧ Conv (logS LL ^ w * V i j k)) ∧ (∀ g, (Gm g).map toLL * U.map (fun a k => PowerSeries.subst (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) (R.γ₀ g PowerSeries.X)) (a k)) = U) ∧ ∃ Cm : Matrix (Fin r) (Fin r) (ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥LL.1), Pm.map toLL * U.map (fun a k => PowerSeries.subst ((1 + PowerSeries.X) ^ l - 1 : PowerSeries ↥LL.1) (a (k - 1))) = (toLL R.Q ^ m) • (U * Cm.map (fun c k => PowerSeries.C (c k))) := by
  intro l _ P K s LL hgood Γ R r m m' Gm Pm Pm' hmul h0 hP hGP
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have hle : K0 K ≤ K.1 := inf_le_left
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := FiniteDimensional.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion_injective hle)
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨c, hu, hφ, hγ, hQ⟩ := pinned R
  simp only [hγ, hφ] at hmul hGP
  obtain ⟨U, V, h1, h2, h3, h4, h5⟩ := letterwise s r _ m m' hgood.1 hgood.2.1 c Γ.gam hu R.Q hQ Gm Pm Pm'
    hmul h0 hP (hGP Γ.gam)
  refine ⟨U, V, m + m', h1, h2, h3, fun g => ?_, ?_⟩
  · rw [hγ, act_X, map_cyc]
    simpa only [act_apply] using h4 g
  · rw [← cyc_natCast l ↥LL.1 l]
    simpa only [phi, act_apply] using h5
end GlobalTheory.HWL
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_invariant_basis_converging_open_disc : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ), ∀ (r m m' : ℕ) (Gm : Γ.Gam → Matrix (Fin r) (Fin r) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) (Pm Pm' : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))), (∀ g h, Gm (g * h) = Gm g * (Gm h).map (letγ (R.γ₀ g))) → (∀ g i j k, PowerSeries.constantCoeff (Gm g i j k) = if i = j then 1 else 0) → Pm * Pm' = (R.Q ^ m') • (1 : Matrix (Fin r) (Fin r) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)))) → (∀ g, (letγ (R.γ₀ g) R.Q ^ m) • (Pm * (Gm g).map (letφ R.φ₀)) = (R.Q ^ m) • (Gm g * Pm.map (letγ (R.γ₀ g)))) → ∃ (U V : Matrix (Fin r) (Fin r) (LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)))) (w : ℕ), U * V = 1 ∧ (∀ i j k, PowerSeries.constantCoeff (U i j k) = if i = j then 1 else 0) ∧ (∀ i j k, Conv (logS LL ^ w * U i j k) ∧ Conv (logS LL ^ w * V i j k)) ∧ (∀ g, (Gm g).map toLL * U.map (fun a k => PowerSeries.subst (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) (R.γ₀ g PowerSeries.X)) (a k)) = U) ∧ ∃ Cm : Matrix (Fin r) (Fin r) (ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥LL.1), Pm.map toLL * U.map (fun a k => PowerSeries.subst ((1 + PowerSeries.X) ^ l - 1 : PowerSeries ↥LL.1) (a (k - 1))) = (toLL R.Q ^ m) • (U * Cm.map (fun c k => PowerSeries.C (c k))) := by
  first | exact @GlobalTheory.HWL.exists_invariant_basis_conv | exact GlobalTheory.HWL.exists_invariant_basis_conv | (intros; apply GlobalTheory.HWL.exists_invariant_basis_conv <;> assumption)
end
section
noncomputable section
namespace GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
set_option maxHeartbeats 1000000
theorem nonempty_cmpS : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI →
    ∀ (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R),
    IoW I → ∀ (E : WEt I) (Mo : NS E), Nonempty (CmpS Mo) := by
  intro l _ P AI hT K s LL hG Γ R I hI E Mo
  haveI := (P.PD K).finK₀
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨β, hβ⟩ := GlobalTheory.HWLBeta.exists_beta l P AI hT LL
  obtain ⟨J, hJ⟩ := GlobalTheory.T.exists_evaluation_convergent_series_Bcris l P AI hT K s LL hG Γ R I hI β hβ
  obtain ⟨Dc, hC, ht⟩ := GlobalTheory.T.exists_openDiscConvergentRing_with_expansions l P AI hT K s LL hG Γ R I hI β hβ J hJ (GlobalTheory.T.cyclotomicPowerSeriesData_lev_isExpansionAtZeta l P K s LL Γ R)
    (GlobalTheory.T.maxUnramified_acts_on_letterIdempotent_image l P AI hT K s LL hG Γ R I hI β hβ)
  obtain ⟨βdR, bT, hP⟩ := GlobalTheory.T.exists_wachModule_periodMap_to_bcris l P AI hT K s LL hG Γ R I hI β hβ E Mo
    (GlobalTheory.T.wachLattice_ainf_sandwich_invert_pi l P AI K s LL hG Γ R I hI E Mo)
  have hF : ∀ T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL), IsCrys (P.PD K) T.ρ → Nonempty (Frame Dc Mo T) := by
    intro T h
    obtain ⟨nb⟩ := GlobalTheory.T.wach_lattice_free_of_crystalline l P AI K s LL hG Γ R I hI E Mo T h
    obtain ⟨m, m', Gm, Pm, Pm', h1, h2, h3, h4, h5, h6⟩ := GlobalTheory.T.exists_wachLattice_matrices_gamma_phi Mo T _ nb
    obtain ⟨U, V, w, k1, -, k3, k4, Cm, k5⟩ := GlobalTheory.T.exists_invariant_basis_converging_open_disc l P K s LL hG Γ R _ m m' Gm Pm Pm' h1 h2 h3 h4
    refine ⟨{
      r := _, w := w, m := m, nb := nb, U := U, V := V, UV := k1
      U_mem := fun i j => hC _ fun k => by rw [ht]; exact (k3 i j k).1
      V_mem := fun i j => hC _ fun k => by rw [ht]; exact (k3 i j k).2
      Gm := Gm, Gm_def := h5
      GU := fun g => ?_
      Pm := Pm, Pm_def := h6, Cm := Cm
      PU := ?_ }⟩
    · rw [funext (γL_apply R g)]
      exact k4 g
    · have e1 : ⇑(φL ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)) (P.PD K).p) = fun a k =>
          PowerSeries.subst ((1 + PowerSeries.X) ^ l - 1 : PowerSeries ↥LL.1) (a (k - 1)) := by
        funext a
        rw [φL_apply, P.PD_p]
      have e2 : toL ↥(OL LL) ↥LL.1 _ (R.Q ^ m) = toLL R.Q ^ m := (toL ↥(OL LL) ↥LL.1 _).map_pow R.Q m
      rw [e1]
      exact k5.trans (congrArg (fun q : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K)) => q • (U * Cm.map cst)) e2.symm)
  refine nonempty_wCmp Dc Mo hP (fun T h => (hF T h).some) fun a ha => ?_
  refine ⟨fun i => PowerSeries.constantCoeff (a i), funext fun i => ?_⟩
  refine GlobalTheory.T.powerSeries_eq_C_of_subst_fixed_not_root_of_unity _ (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) (R.γ₀ Γ.gam PowerSeries.X)) ?_ ?_ (a i) ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (R.γ₀_X _).1, map_zero]
  · intro k hk
    rw [PowerSeries.coeff_map, (R.γ₀_X _).2]
    exact chi_gam_pow_ne_one hG Γ k hk
  · rw [γL_apply] at ha
    exact congrFun ha i
end GlobalTheory.HWL.Cmp
end
end
section
noncomputable section
namespace GlobalTheory.HWL.EtMod
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
section Concrete
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
theorem nonempty_wEt : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → (∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)), ∃ e : Module.Basis (Fin (Module.finrank ↥(OL LL) ↥T.L.T)) (RW LL) (TW (RW LL) T), EtBasis I T e) → Nonempty (WEt I) := by
  intro l _ P AI K s LL hg Γ R I hI h
  choose e he using h
  obtain ⟨h1, h2, -⟩ := GlobalTheory.T.wachInclusion_injective_saturated_inter l P AI K s LL hg Γ R I hI
  refine exists_et I (fun g h x => gRW_mul AI LL _ _ x) (fun g x => phi_gRW AI LL _ x) h1 h2
    (fun p q A A' U hA hA' hU hφ => GlobalTheory.T.fixedByCyclotomicKernel_etalePhi_solution_mem_wach l P AI K s LL hg Γ R I hI p q A A' 0 U hA hA'
      (fun i j g hgK hχ => hU i j ⟨g, hgK⟩ ((res_eq_one_iff Γ _).2 hχ)) ?_) e
    (fun T g hg => (he T).1 g ((res_eq_one_iff Γ g).1 hg)) (fun T => (he T).2)
  rw [hφ, Matrix.map_zero _ (map_zero _), add_zero]
end Concrete
end GlobalTheory.HWL.EtMod
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
namespace GlobalTheory.HWL.IoLayer
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
theorem γ₀_X_eq {K : FinExt l} {s : ℕ} {LL : FinExt l} {Γ : GamS P K s LL} (R : WSer Γ)
    (g : ↥(GK K)) (c : ℤ_[l]) (hc : (c : ℚ_[l]) = (P.χQ g : ℚ_[l])) :
    R.γ₀ (Γ.resΓ g) X = PowerSeries.map (algebraMap ℤ_[l] ↥(OL LL)) (binomialSeries ℤ_[l] c) - 1 := by
  have h0 : R.φ₀ X = (1 + X) ^ l - 1 := by rw [R.φ₀_X, R.q₀_def, P.PD_p]
  obtain ⟨_, _, hl0, hlu, -⟩ := GlobalTheory.Per.integers_completeDVR l LL
  have hlin : (Γ.χΓ (Γ.resΓ g) : ↥(OL LL)) = algebraMap ℤ_[l] ↥(OL LL) c := by
    apply Subtype.ext
    have := Γ.χΓ_res g
    rw [P.PD_χ, ← hc] at this
    exact this
  have hact := (GlobalTheory.Cyc.act_unique l ↥(OL LL) hl0 hlu (R.γ₀ (Γ.resΓ g)) R.φ₀ c h0
    (R.γ₀_comm _) (R.γ₀_X _).1 ((R.γ₀_X _).2.trans hlin)).2
  rw [hact, (GlobalTheory.T.cyclotomicPowerSeriesAlgHom_action_laws l ↥(OL LL)).1, GlobalTheory.Cyc.cyc]
end GlobalTheory.HWL.IoLayer
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
namespace GlobalTheory.HWL.IoLayer
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
set_option maxHeartbeats 1000000
theorem main : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ), ∃ I : IoS AI R, IoW I := by
  intro l _ P AI K s LL hG Γ R
  haveI := (P.PD K).finK₀
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨u, hu, huniq⟩ := GlobalTheory.UnramIdem.exists_prod_hom l P K s LL hG Γ.emb Γ.emb_bij
  have he := εroot_sub_not_unit AI s
  haveI := (GlobalTheory.HWL.TensorWitt.main l LL).2.2.2.2 _ he
  obtain ⟨io, hπ, hc⟩ := let_exists
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1) : RA LL) u
  have hπ' := hπ.trans (tmul_sub_one LL _)
  have h0 : R.φ₀ X = (1 + X) ^ l - 1 := by rw [R.φ₀_X, R.q₀_def, P.PD_p]
  have h1 : io.comp (letφ R.φ₀) = (φRA LL).comp io := by
    have ht := teich_pow LL (AI.εroot s)
    have he' : ¬ IsUnit (AI.εroot s ^ l - 1) := fun h => he (by
      rw [← geom_sum_mul] at h
      exact isUnit_of_mul_isUnit_right h)
    refine comm_φ l R.φ₀ h0 io u hc (φRA LL) _ hπ' ((φRA_teich LL _).trans ht) ?_
      (sepRA' LL _ he' _ ht)
    refine huniq _ _ _ fun c m hm hl hcm o ho => ?_
    obtain ⟨xb, hxb⟩ := GlobalTheory.MemLoc.exists_isTiltOf (c : Om l) m hm hl hcm
    have e1 := hu c m hm hl hcm xb hxb o ho
    have e2 := hu (c ^ l) m hm hl
      (by rw [SubmonoidClass.coe_pow, ← pow_mul, mul_comm, pow_mul, hcm, one_pow]) (xb ^ l)
      (tilt_pow hxb l) (shift _ _ o) (fun i => by
        have := DFunLike.congr_fun (Γ.emb_σ (i - 1)) c
        rw [sub_add_cancel, AlgHom.comp_apply, sigma_root K c m hm hl hcm] at this
        rw [this]
        exact ho (i - 1))
    exact e2.trans ((congrArg (φRA LL) e1).trans (φRA_teich LL xb)).symm
  have h2 : ∀ g : ↥(GK K), io.comp (letγ (R.γ₀ (Γ.resΓ g))) = (gRA AI LL (g : GQ l)).comp io := by
    intro g
    obtain ⟨χ, hχ, -⟩ := GlobalTheory.Cyc.exists_integral_cyclotomicChar l P
    obtain ⟨⟨io0, hio0, -⟩, -⟩ := GlobalTheory.Cyc.IoMap.main l _ he
    have he' : ¬ IsUnit (AI.actT g (AI.εroot s) - 1) := fun h => he (by
      have := h.map (AI.actT g).symm
      rwa [map_sub, map_one, RingEquiv.symm_apply_apply] at this)
    have e0 := (io_zl LL _ _ he io hπ io0 hio0 (binomialSeries ℤ_[l] (χ g : ℤ_[l]))).trans
      (congrArg (fun w : Ainf l => ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w : RA LL))
        (io_binomial AI s g _ (hχ g) io0 hio0))
    refine comm_γ _ _ (γ₀_X_eq R g _ (hχ g)) io u hc (gRA AI LL g) _ _ hπ' e0 (gRA_teich AI LL g _) ?_
      (sepRA' LL _ he' _ rfl)
    refine huniq _ _ _ fun c m hm hl hcm o ho => ?_
    obtain ⟨xb, hxb⟩ := GlobalTheory.MemLoc.exists_isTiltOf (c : Om l) m hm hl hcm
    have e1 := hu c m hm hl hcm xb hxb o ho
    have e2 := actT_tilt AI g c (g.2 ⟨c, c.2.1⟩) m hm hl xb hxb
    have e3 := gRA_teich AI LL g xb
    rw [e2] at e3
    exact e1.trans ((congrArg (gRA AI LL g) e1).trans e3).symm
  obtain ⟨I, hI⟩ := assemble R (inclR LL) (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l)) _
    (φRA LL) (fun g : ↥(GK K) => gRA AI LL (g : GQ l)) (inclR_φRA LL) (fun g => inclR_gRA AI LL g)
    (by rw [P.PD_p]; exact (GlobalTheory.HWL.TensorWitt.main l LL).1) io hπ
    (isUnit_inclR LL _ (εroot_ne_one AI s)) h1 h2
  refine ⟨I, fun c m hm hl hcm xb hxb o ho => ?_⟩
  rw [hI, ← cst_apply, hc]
  exact hu c m hm hl hcm xb hxb o ho
end GlobalTheory.HWL.IoLayer
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_gammaLayer_padic_coordinates : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ Γ : GamS P K s LL, (∃ lam : ↥Γ.GKs →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ Γ.resΓ (g : ↥(GK K)) = 1) ∧ (∀ g, lam g = Multiplicative.ofAdd 1 ↔ Γ.resΓ (g : ↥(GK K)) = Γ.gam) ∧ (∃ g, lam g = Multiplicative.ofAdd 1) ∧ IsClosed (Γ.GKs : Set ↥(GK K))) ∧ ∃ lam : ↥(GK K) →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ Γ.resΓ g ∈ Γ.DelF) ∧ (∀ g, Γ.resΓ g = Γ.gamK → lam g = Multiplicative.ofAdd 1) := by
  first | exact @GlobalTheory.HWL.Coord.exists_gamma_coordinates | exact GlobalTheory.HWL.Coord.exists_gamma_coordinates | (intros; apply GlobalTheory.HWL.Coord.exists_gamma_coordinates <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HerrClassMaps
theorem exists_classMaps : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ)
    (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I →
    ∀ E : WEt I, Nonempty (WCl E) := by
  intro l _ P AI K s LL hg Γ R I _ E
  have := compact_GK K
  have hT : ∀ T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL),
      Setup (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l)) l T := fun T =>
    ⟨⟨(GlobalTheory.T.frobenius_sub_one_wittTensorLattice_surjective_fixed l K LL T).1, fun b => ((GlobalTheory.T.frobenius_sub_one_wittTensorLattice_surjective_fixed l K LL T).2.1 b).1⟩, GlobalTheory.T.exists_weak_topology_witt_tilt_tensor l P AI K LL T⟩
  exact nonempty_cl (l := l) (I := I) (gRW_one AI LL) (fun g h => gRW_mul AI LL (g : GQ l) (h : GQ l))
    (fun g => phi_gRW AI LL (g : GQ l)) hT (GlobalTheory.T.exists_gammaLayer_padic_coordinates l P K s LL hg Γ) E
end GlobalTheory.HerrClassMaps
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL.Assembly
theorem exists_wach (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (hT : LocTied l P AI)
    (hF : FaithH AI) (hW : WachEx AI) :
    ∃ H : LocHW l P, ∃ F : LocFon l P AI H, Nonempty (LocCmpT l P AI H F) := by
  obtain ⟨ht, hπ, -⟩ := GlobalTheory.MemLoc.TiedUnif.tied_uniformiser l P AI hT
  refine exists_of_layers P AI (fun K s LL g => ?_) ht hπ
  obtain ⟨Γ⟩ := GlobalTheory.HWL.GroupLayer.nonempty_gamS l P K s LL g
  obtain ⟨R⟩ := GlobalTheory.HWL.Ser.nonempty_wSer l P K s LL g Γ
  obtain ⟨I, hI⟩ := GlobalTheory.HWL.IoLayer.main l P AI K s LL g Γ R
  obtain ⟨E⟩ := GlobalTheory.HWL.EtMod.nonempty_wEt l P AI K s LL g Γ R I hI (GlobalTheory.EtaleBasis.exists_etBasis l P AI hF K s LL g Γ R I hI)
  obtain ⟨Mo⟩ := hW K s LL g Γ R I hI E
  obtain ⟨Cl⟩ := GlobalTheory.HerrClassMaps.exists_classMaps l P AI K s LL g Γ R I hI E
  obtain ⟨Cm⟩ := GlobalTheory.HWL.Cmp.nonempty_cmpS l P AI hT K s LL g Γ R I hI E Mo
  exact ⟨⟨Γ, R, I, hI, E, Mo, Cl, Cm⟩⟩
end GlobalTheory.HWL.Assembly
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_local_wach_functor : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), LocTied l P AI → FaithH AI → WachEx AI → ∃ H : LocHW l P, ∃ F : LocFon l P AI H, Nonempty (LocCmpT l P AI H F) := by
  first | exact @GlobalTheory.HWL.Assembly.exists_wach | exact GlobalTheory.HWL.Assembly.exists_wach | (intros; apply GlobalTheory.HWL.Assembly.exists_wach <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL
theorem exists_hwOf_fonOf_cmpOf : ∀ (L : LocTheory) (A : ∀ (l : ℕ) [Fact l.Prime], LocAinf l (L l)), (∀ (l : ℕ) [Fact l.Prime], LocTied l (L l) (A l)) → (∀ (l : ℕ) [Fact l.Prime], WachEx (A l)) → ∃ (H : HWOf L) (F : FonOf L A H), Nonempty (CmpOf L A H F) := by
  intro L A hT hW
  have key : ∀ (l : ℕ) [Fact l.Prime], ∃ H : LocHW l (L l), ∃ F : LocFon l (L l) (A l) H,
      Nonempty (LocCmpT l (L l) (A l) H F) := fun l _ =>
    GlobalTheory.T.exists_local_wach_functor l (L l) (A l) (hT l) (GlobalTheory.T.cyclotomicKernel_tilt_invariants_faithful l (L l) (A l)) (hW l)
  choose H F hC using key
  exact ⟨fun l _ => H l, fun l _ => F l, ⟨fun l _ => (hC l).some⟩⟩
end GlobalTheory.HWL
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : LocTheory) (A : ∀ (l : ℕ) [Fact l.Prime], LocAinf l (L l)), (∀ (l : ℕ) [Fact l.Prime], LocTied l (L l) (A l)) → (∀ (l : ℕ) [Fact l.Prime], WachEx (A l)) → ∃ (H : HWOf L) (F : FonOf L A H), Nonempty (CmpOf L A H F) := by
  first | exact @GlobalTheory.HWL.exists_hwOf_fonOf_cmpOf | exact GlobalTheory.HWL.exists_hwOf_fonOf_cmpOf | (intros; apply GlobalTheory.HWL.exists_hwOf_fonOf_cmpOf <;> assumption)
