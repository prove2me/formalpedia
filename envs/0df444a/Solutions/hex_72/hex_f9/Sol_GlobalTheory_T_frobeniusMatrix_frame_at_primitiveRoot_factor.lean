-- Prove2me | solution 1 for GlobalTheory.T.frobeniusMatrix_frame_at_primitiveRoot_factor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:14.497519+00:00
-- url     : https://prove2.me/submissions/512e8ed7-179e-4152-bbb5-9bbc5385b9c8

import Mathlib
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_18.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactorStatement
import Theorems.hex_70.hex_54.Thm_GlobalTheory_Cmp_JumpDict_filV_sep
import Theorems.hex_81.hex_fa.Thm_GlobalTheory_Cyc_minpoly_unramifiedSubfield_eq_cyclotomic
import Theorems.hex_34.hex_ee.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GradedSeries_levN_mem_Nlev
import Theorems.hex_42.hex_74.Thm_GlobalTheory_LevelCompare_approx
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_LevelCompare_coeffForm_iff_spans
import Theorems.hex_f3.hex_28.Thm_GlobalTheory_LevelCompare_coeff_mem_of_graded
import Theorems.hex_5b.hex_b9.Thm_GlobalTheory_LevelCompare_div_coeff
import Theorems.hex_57.hex_c3.Thm_GlobalTheory_LevelCompare_div_mem_iff
import Theorems.hex_eb.hex_df.Thm_GlobalTheory_LevelCompare_exists_div
import Theorems.hex_f8.hex_e6.Thm_GlobalTheory_LevelCompare_filC_antitone
import Theorems.hex_85.hex_e1.Thm_GlobalTheory_LevelCompare_latticeAtLevels_iff_upToLevel
import Theorems.hex_57.hex_6c.Thm_GlobalTheory_LevelCompare_levN_letE
import Theorems.hex_0f.hex_70.Thm_GlobalTheory_LevelCompare_pt_iff
import Theorems.hex_30.hex_fb.Thm_GlobalTheory_LevelCompare_serSpan_eq_graded
import Theorems.hex_c3.hex_3b.Thm_GlobalTheory_LevelCompare_serSpan_eq_std_iff
import Theorems.hex_c0.hex_5a.Thm_GlobalTheory_LevelCompare_single_mem_shiftSer
import Theorems.hex_13.hex_90.Thm_GlobalTheory_LevelCompare_toDR_Dlet
import Theorems.hex_74.hex_74.Thm_GlobalTheory_LevelCompare_toDR_FilLet
import Theorems.hex_4c.hex_5b.Thm_GlobalTheory_NL_CompD_coords_ker
import Theorems.hex_be.hex_68.Thm_GlobalTheory_NL_CompD_coords_mu
import Theorems.hex_9d.hex_a9.Thm_GlobalTheory_NL_CompD_coords_smul
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_NL_CompD_coords_surj
import Theorems.hex_d7.hex_0c.Thm_GlobalTheory_NL_CompD_exists_conj
import Theorems.hex_07.hex_d4.Thm_GlobalTheory_NL_CompD_exists_factor
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_NL_CompD_exists_lift
import Theorems.hex_92.hex_c1.Thm_GlobalTheory_NL_CompD_filAt_iff
import Theorems.hex_ff.hex_55.Thm_GlobalTheory_NL_CompD_finite_DcrisL
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_NL_CompD_indep_of_span
import Theorems.hex_ce.hex_19.Thm_GlobalTheory_NL_CompD_mem_FilV_of_comp
import Theorems.hex_b6.hex_21.Thm_GlobalTheory_NL_CompD_mu_iota_mem
import Theorems.hex_36.hex_56.Thm_GlobalTheory_NL_CompD_mu_one
import Theorems.hex_96.hex_1b.Thm_GlobalTheory_NL_CompD_om_mul_mem_Fil
import Theorems.hex_24.hex_8f.Thm_GlobalTheory_NL_CompD_others_le_compKer
import Theorems.hex_1a.hex_67.Thm_GlobalTheory_NL_EvdR_exists_ev_dR
import Theorems.hex_65.hex_31.Thm_GlobalTheory_NL_GradedLat_graded_of_level_le
import Theorems.hex_c7.hex_c4.Thm_GlobalTheory_NL_LatFil_conv_mem
import Theorems.hex_90.hex_91.Thm_GlobalTheory_NL_LatFil_conv_one
import Theorems.hex_98.hex_3a.Thm_GlobalTheory_NL_LatFil_crd_compKer
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_NL_LatFil_crd_filV
import Theorems.hex_12.hex_a3.Thm_GlobalTheory_NL_LatFil_crd_mulVR
import Theorems.hex_b6.hex_f0.Thm_GlobalTheory_NL_LatFil_crd_smul
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_NL_LatFil_crd_sum_tmul
import Theorems.hex_f7.hex_1f.Thm_GlobalTheory_NL_LatFil_crd_sup
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_NL_LatFil_finrank_le
import Theorems.hex_36.hex_3d.Thm_GlobalTheory_NL_LatFil_mem_sup_iff
import Theorems.hex_91.hex_ab.Thm_GlobalTheory_NL_LatFil_single_mem_iff
import Theorems.hex_92.hex_ab.Thm_GlobalTheory_NL_LatFil_sum_tmul_mem_filV
import Theorems.hex_6f.hex_9b.Thm_GlobalTheory_NL_LatLevel_approx_step
import Theorems.hex_c7.hex_4a.Thm_GlobalTheory_NL_LevPt_lev_values
import Theorems.hex_26.hex_91.Thm_GlobalTheory_NL_LowLevel_conv_one
import Theorems.hex_ed.hex_64.Thm_GlobalTheory_NL_LowLevel_exists_primitive
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_NL_LowLevel_low_span
import Theorems.hex_bd.hex_ce.Thm_GlobalTheory_NL_LowLevel_pow_pow_pred
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_NL_LowLevel_pullback_span
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
import Theorems.hex_3c.hex_8b.Thm_GlobalTheory_NL_Points_card_emb
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_NL_Points_points
import Theorems.hex_8f.hex_00.Thm_GlobalTheory_NL_Points_pt_props
import Theorems.hex_80.hex_27.Thm_GlobalTheory_NL_Points_unramifiedSubfield_le_cyclotomicExt
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_NL_WDiv_lev_dense
import Theorems.hex_ab.hex_25.Thm_GlobalTheory_NL_WDiv_root_integral
import Theorems.hex_09.hex_b6.Thm_GlobalTheory_NL_WDiv_weierstrass_dense
import Theorems.hex_08.hex_b5.Thm_GlobalTheory_NL_lev_at_root_of_unity
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_8d.hex_3e.Thm_GlobalTheory_Per_DdREqDcris_FildR_eq
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_Per_DdREqDcris_map_Dcris_eq
import Theorems.hex_28.hex_ab.Thm_GlobalTheory_Per_DeRhamSpan_tied_deRham_span
import Theorems.hex_15.hex_c6.Thm_GlobalTheory_Per_FilCount_filV_antitone
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_Per_FilCount_filV_exhaustive
import Theorems.hex_c4.hex_2d.Thm_GlobalTheory_Per_FilLetUnram_iSupIndep_DdRE
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_Per_FilLetUnram_toDR_FilLet
import Theorems.hex_c1.hex_e6.Thm_GlobalTheory_Per_LetterDim_tied_letter_component_finrank
import Theorems.hex_f6.hex_87.Thm_GlobalTheory_Per_Sen_adapted_basis_jumps
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_Per_TiedDdR_ddR_finrank_le
import Theorems.hex_56.hex_59.Thm_GlobalTheory_RegularRing_isField_of_tied
import Theorems.hex_80.hex_76.Thm_GlobalTheory_SenLines_AllRoots_zeta_isPrimitiveRoot
import Theorems.hex_46.hex_d5.Thm_GlobalTheory_SenLines_Coords_coeff_eq_of_apply
import Theorems.hex_e0.hex_8d.Thm_GlobalTheory_SenLines_Coords_lines_injective
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_SenLines_Coords_lines_sum
import Theorems.hex_94.hex_35.Thm_GlobalTheory_SenLines_Coords_serAct_lines
import Theorems.hex_17.hex_a3.Thm_GlobalTheory_SenLines_Coords_zc_nat
import Theorems.hex_1c.hex_e6.Thm_GlobalTheory_SenLines_SplitFil_spanIsLines_of_graded
import Theorems.hex_db.hex_90.Thm_GlobalTheory_SenLines_serAct_one
import Theorems.hex_17.hex_ee.Thm_GlobalTheory_T_crystallineFrobenius_bijOn_letters_directSum
import Theorems.hex_56.hex_2a.Thm_GlobalTheory_T_deRhamComponent_wachLetter_basis_filtration
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_T_wachExpansion_basis_divisibility
import Theorems.hex_48.hex_4f.Thm_GlobalTheory_T_wachLattice_expansions_std_below_level
import Theorems.hex_45.hex_af.Thm_GlobalTheory_T_wach_expansions_span_full_lattice
import Theorems.hex_12.hex_2a.Thm_GlobalTheory_T_wach_image_deRham_plus_component_level
import Theorems.hex_ba.hex_4e.Thm_GlobalTheory_WachRoots_exists_perm_of_map_eq
import Theorems.hex_1a.hex_61.Thm_GlobalTheory_WachRoots_lev_eq_exp
import Theorems.hex_ea.hex_1f.Thm_GlobalTheory_WachRoots_lines_zero_eq
import Theorems.hex_fc.hex_dc.Thm_GlobalTheory_WachRoots_phiNlev_eq
import Theorems.hex_eb.hex_e3.Thm_GlobalTheory_WachRoots_rescale_C_X_pow
import Theorems.hex_21.hex_41.Thm_GlobalTheory_WachRoots_shiftSer_eq_graded
import Theorems.hex_31.hex_c1.Thm_GlobalTheory_WachRoots_toDR_Dlet_eq
import Theorems.hex_c2.hex_19.Thm_P2M_GlobalTheory_LevelCompare_finite__Di_d79822f0d1e0
import Theorems.hex_08.hex_2b.Thm_P2M_GlobalTheory_WachRoots__D_smulA_8f30e8855f32
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
theorem fil_iff [IsDomain O] [IsFractionRing O LL] [FiniteDimensional LL ↥(ιDi W T i)] (τ : K →ₐ[Qp] LL)
    (hd : ∀ (f : LL⟦X⟧) (m : ℕ), ∃ (a : LetA O n) (c : LL), c ≠ 0 ∧ X ^ m ∣ c • W.lev i ζ a - f)
    (hinj : ∀ d ∈ ιDi W T i, d ∈ GlobalTheory.NL.CompD.others PD T τ → d = 0)
    (hsurj : ∀ w ∈ DdRE PD T.ρ τ, ∃ d ∈ ιDi W T i, d - w ∈ GlobalTheory.NL.CompD.others PD T τ) :
    (Nlev W T i ζ = gradedSer fun a => toDR (PD := PD) T (FilLet W T i τ a)) ↔
      (∀ (x : ↥(W.N T)) (k : ℤ), W.levN T i ζ ((letE i : LetA O n) • x) k ∈
        ιDi W T i ⊓ FilC (PD := PD) T τ (-k)) ∧
      ∀ (k : ℤ), ∀ w ∈ FildR PD T.ρ τ (-k), ∃ (x : ↥(W.N T)) (c : LL), c ≠ 0 ∧
        (∀ j < k, c • W.levN T i ζ ((letE i : LetA O n) • x) j ∈ FilC (PD := PD) T τ (-j + 1)) ∧
        c • W.levN T i ζ ((letE i : LetA O n) • x) k - w ∈ FilC (PD := PD) T τ (-k + 1) := by
  simp only [levN_letE, toDR_FilLet]
  have hA : Antitone fun a => ιDi W T i ⊓ FilC (PD := PD) T τ a := fun a b hab =>
    inf_le_inf_left _ (filC_antitone T τ hab)
  constructor
  · intro h
    refine ⟨fun x k => coeff_mem_of_graded hA (h ▸ levN_mem_Nlev W T i ζ x) k, fun k w hw => ?_⟩
    obtain ⟨d, hD, hdw⟩ := hsurj w hw.1
    have h1 : d ∈ ιDi W T i ⊓ FilC (PD := PD) T τ (-k) :=
      ⟨hD, by rw [← add_sub_cancel w d]; exact Submodule.add_mem_sup hw hdw⟩
    obtain ⟨x, c, hc, e⟩ := approx W T i ζ hd k
      (h.ge (Submodule.mem_iSup_of_mem (-k) (single_mem_shiftSer k h1)))
    refine ⟨x, c, hc, fun j hj => ?_, ?_⟩
    · rw [e j hj.le, Pi.single_eq_of_ne hj.ne]; exact zero_mem _
    · rw [e k le_rfl, Pi.single_eq_same]; exact Submodule.mem_sup_right hdw
  · rintro ⟨h1, h2⟩
    refine serSpan_eq_graded _ hA (Submodule.finiteDimensional_of_le (iSup_le fun _ => inf_le_left))
      (fun x hx => ?_) _ (by rintro _ ⟨x, rfl⟩; exact h1 x) fun k d hd => ?_
    · obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hx 0).2
      have h3 : y = 0 := GlobalTheory.Cmp.JumpDict.filV_sep PD (LL := LL) y fun a => by
        obtain ⟨y', hy', z', hz', e'⟩ := Submodule.mem_sup.1 (hx a).2
        have h4 : y - y' = z' - z := by rw [sub_eq_sub_iff_add_eq_add, e, add_comm, e']
        have h5 := (Submodule.disjoint_def.1 (GlobalTheory.Per.FilLetUnram.iSupIndep_DdRE PD T.ρ τ)) (y - y')
          (sub_mem hy.1 hy'.1) (h4 ▸ sub_mem hz' hz)
        rw [sub_eq_zero.1 h5]
        exact hy'.2
      rw [h3, zero_add] at e
      exact hinj x (hx 0).1 (e ▸ hz)
    · obtain ⟨w, hw, z, hz, e⟩ := Submodule.mem_sup.1 hd.2
      obtain ⟨x, c, -, h3, h4⟩ := h2 k w hw
      refine ⟨c • W.levN T i ζ x, Submodule.smul_mem _ _ (levN_mem_Nlev W T i ζ x),
        fun j hj => ⟨Submodule.smul_mem _ _ (h1 x j).1, h3 j hj⟩,
        sub_mem (Submodule.smul_mem _ _ (h1 x k).1) hd.1, ?_⟩
      rw [← e, ← sub_sub]
      exact sub_mem h4 (Submodule.mem_sup_right hz)
end Generic
end GlobalTheory.LevelCompare
end
end
section
noncomputable section
namespace GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
theorem pull_iff [FiniteDimensional LL ↥(ιDi W T i)] {w : LL⟦X⟧} (hw : IsUnit w) (hQ : W.lev i ζ W.Q = X * w) :
    phiNlev W T i ζ = shiftSer 0 (toDR (PD := PD) T (Dlet W T i)) ↔
      (∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ),
        W.levN T i ζ ⟨_, hk⟩ j ∈ ιDi W T i ∧ (j < k → W.levN T i ζ ⟨_, hk⟩ j = 0)) ∧
      Submodule.span LL {w | ∃ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
        w = W.levN T i ζ ⟨_, hk⟩ k} = ιDi W T i := by
  have hw0 : constantCoeff w ≠ 0 := (isUnit_iff_constantCoeff.1 hw).ne_zero
  have hex : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
      ∃ u ∈ {u | ∃ y ∈ W.N T, IsExpansion W T i ζ (W.φD T y) u},
        serMul ((X * w) ^ k) u = W.levN T i ζ ⟨_, hk⟩ := fun x k hk => by
    obtain ⟨u, hu, h⟩ := exists_div hw k (W.levN_supp T i ζ ⟨_, hk⟩)
    exact ⟨u, ⟨x, x.2, hu, k, hk, by rw [map_pow, hQ, h]⟩, h⟩
  rw [toDR_Dlet, phiNlev, serSpan_eq_std_iff _ _ (by rintro _ ⟨x, -, h⟩; exact h.1)]
  have h1 : (∀ y ∈ {u | ∃ y ∈ W.N T, IsExpansion W T i ζ (W.φD T y) u}, y ∈ shiftSer 0 (ιDi W T i)) ↔
      ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ),
        W.levN T i ζ ⟨_, hk⟩ j ∈ ιDi W T i ∧ (j < k → W.levN T i ζ ⟨_, hk⟩ j = 0) := by
    constructor
    · intro h x k hk j
      obtain ⟨u, hu, e⟩ := hex x k hk
      have := (div_mem_iff hw k hu.choose_spec.2.1 _).1 (h u hu)
      rw [e] at this
      exact ⟨this.2 j, fun hj => this.1 j (by omega)⟩
    · rintro h u ⟨x, hx, hu, k, hk, e⟩
      rw [map_pow, hQ] at e
      rw [div_mem_iff hw k hu, e]
      exact ⟨fun j hj => (h ⟨x, hx⟩ k hk j).2 (by omega), fun j => (h ⟨x, hx⟩ k hk j).1⟩
  rw [← h1]
  refine and_congr_right fun h => Eq.congr_left (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨u, ⟨x, hx, hu, k, hk, e⟩, rfl⟩
    rw [map_pow, hQ] at e
    have e2 := congrFun e k
    rw [div_coeff w k (h u ⟨x, hx, hu, k, hk, by rw [map_pow, hQ, e]⟩).1] at e2
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (pow_ne_zero k hw0), e2]
    exact Submodule.subset_span ⟨⟨x, hx⟩, k, hk, rfl⟩
  · rintro _ ⟨x, k, hk, rfl⟩
    obtain ⟨u, hu, e⟩ := hex x k hk
    rw [← e, div_coeff w k (h u hu).1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hu, rfl⟩)
end Generic
end GlobalTheory.LevelCompare
end
end
section
noncomputable section
namespace GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
theorem spanAt_iff [CharZero LL] [IsDomain O] [IsFractionRing O LL] (hT : IsCrys PD T.ρ) (τ : K →ₐ[Qp] LL)
    (hζ : IsPrimitiveRoot ζ (PD.p ^ W.s)) (hO : ∃ μ : O, algebraMap O LL μ = ζ)
    (ι : LL →ₐ[Qp] BdR) (hι : ∀ c, ι (τ c) = algebraMap K BdR c)
    (c1 : ∀ (r : ℕ) (d : Fin r → T.V ⊗[Qp] B) (b : Fin r → BdR), (∀ a, d a ∈ DcrisL PD T.ρ (W.emb i)) →
      LinearIndependent LL d →
      ∑ a, mulVR T (b a) (ιV PD (LL := LL) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0)
    (c3 : ∀ w ∈ DdRE PD T.ρ τ, ∃ d ∈ DcrisL PD T.ρ (W.emb i),
      ιV PD (LL := LL) (V := T.V) d - w ∈ GlobalTheory.NL.CompD.others PD T τ) :
    SpanAt W T i ζ τ ↔ CoeffAt W T i ζ τ := by
  haveI := finite_ιDi W T i hT
  obtain ⟨w, hw, hQ⟩ := ((GlobalTheory.NL.LevPt.lev_values W i ζ ⟨_, hζ⟩).2.2.1 hζ).1
  refine and_congr (pull_iff W T i ζ hw hQ) (fil_iff W T i ζ τ ?_ ?_ fun w hw => ?_)
  · obtain ⟨μ, rfl⟩ := hO
    exact GlobalTheory.NL.WDiv.lev_dense W i μ hζ
  · rintro _ ⟨d, hd, rfl⟩ ho
    by_cases h0 : d = 0
    · rw [h0, map_zero]
    have h1 := c1 1 (fun _ => d) (fun _ => 1) (fun _ => hd) (linearIndependent_unique_iff.2 h0) (by
      rw [Fin.sum_univ_one, show mulVR T (1 : BdR) (ιV PD (LL := LL) (V := T.V) d) = _ from
        GlobalTheory.NL.CompD.mu_one (LL := LL) _]
      exact GlobalTheory.NL.CompD.others_le_compKer PD T τ ι hι ho) 0
    exact absurd (by rw [← mul_one (PD.ι _), h1, mul_zero]; exact zero_mem _) PD.not_mem_filtration_two
  · obtain ⟨d, hd, e⟩ := c3 w hw
    exact ⟨_, ⟨d, hd, rfl⟩, e⟩
end Generic
end GlobalTheory.LevelCompare
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
theorem ddR_le {AI : LocAinf l P} (ht : LocTied l P AI) (K LL : FinExt l) (T : Lt K LL)
    (hc : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1)
    (hc0 : Nat.card (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥(K0 K)) (hT : IsCrys (P.PD K) T.ρ)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) :
    DdR (P.PD K) T.ρ ≤ (DcrisL (P.PD K) T.ρ (τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1))).map
      (ιV (P.PD K) (LL := ↥LL.1) (V := T.V)) ⊔ others (P.PD K) T τ := by
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := (P.PD K).finK₀
  rw [Nat.card_eq_fintype_card] at hc hc0
  intro y hy
  obtain ⟨m, c, d, hd, rfl⟩ := (GlobalTheory.Per.CrisDR.isDR_of_isCrys l _ _ ht K LL T.V T.ρ hT).2 y hy
  exact Submodule.sum_mem _ fun j _ => mu_iota_mem (P.PD K) T hc hc0 τ (c j) (d j) (hd j)
end Local
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Period
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
theorem indep (τ : K →ₐ[Qp] LL) (ι : LL →ₐ[Qp] BdR) (hι : ∀ c, ι (τ c) = algebraMap K BdR c)
    (D : Submodule LL (T.V ⊗[Qp] B)) [FiniteDimensional LL D] (hD : finrank LL D = finrank LL T.V)
    (hle : DdR PD T.ρ ≤ D.map (ιV PD (LL := LL) (V := T.V)) ⊔ others PD T τ)
    (hspan : ∀ y : T.V ⊗[Qp] BdR, ∃ (m : ℕ) (b : Fin m → BdR) (d : Fin m → T.V ⊗[Qp] BdR),
      (∀ i, d i ∈ DdR PD T.ρ) ∧ y = ∑ i, mu Qp LL T.V (b i) (d i))
    (r : ℕ) (d : Fin r → T.V ⊗[Qp] B) (b : Fin r → BdR) (hd : ∀ a, d a ∈ D)
    (hli : LinearIndependent LL d)
    (h : ∑ a, mulVR T (b a) (ιV PD (LL := LL) (V := T.V) (d a)) ∈ compKer T ι) (a : Fin r) : b a = 0 := by
  let v := Module.finBasis LL T.V
  let A : D →+ (Fin (finrank LL T.V) → BdR) := (coords v ι).toAddMonoidHom.comp
    ((ιV PD (LL := LL) (V := T.V)) ∘ₗ D.subtype).toAddMonoidHom
  have hA : ∀ x : D, A x = coords v ι (ιV PD (LL := LL) (V := T.V) x) := fun _ => rfl
  have hl := indep_of_span ι hD A (fun c x => by rw [hA, hA, Submodule.coe_smul, map_smul, coords_smul])
    (by
      rw [eq_top_iff]
      intro f _
      obtain ⟨y, rfl⟩ := coords_surj v ι f
      obtain ⟨m, b, w, hw, rfl⟩ := hspan y
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [coords_mu]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨_, ⟨x, hx, rfl⟩, u, hu, e⟩ := Submodule.mem_sup.1 (hle (hw i))
      rw [← e, map_add, coords_ker T v ι u (others_le_compKer PD T τ ι hι hu), add_zero]
      exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    (fun a => ⟨d a, hd a⟩) (LinearIndependent.of_comp D.subtype hli)
  refine Fintype.linearIndependent_iff.1 hl b ?_ a
  have := coords_ker T v ι _ h
  rw [map_sum] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => (coords_mu v ι _ _).symm
end Period
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
theorem mem_FilV_local [IsDomain P.R.BdR] (K LL : FinExt l) (T : Lt K LL) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR) (hι : ∀ c, ι (τ c) = algebraMap ↥K.1 P.R.BdR c) (a : ℤ)
    (y : T.V ⊗[ℚ_[l]] P.R.BdR) (hy : y ∈ DdRE (P.PD K) T.ρ τ)
    (h : y ∈ compKer T ι ⊔ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a) :
    y ∈ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a := by
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hE := AlgHom.card ℚ_[l] ↥LL.1 (Om l)
  obtain ⟨σ₀, hσ₀⟩ := exists_factor hE ι
  refine mem_FilV_of_comp (P.PD K) T hE τ ι a (om_mul_mem_Fil _ K a) (fun σ hσ => ?_) y hy h
  obtain ⟨g, hg⟩ := exists_conj K LL τ σ₀ σ (fun k => (algebraMap (Om l) P.R.BdR).injective
    (by rw [← hσ₀, hι]; rfl)) hσ
  exact ⟨g, fun c => by rw [P.PD_actdR, hσ₀, P.actQdR_Om, hg]⟩
end Local
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
theorem component_tied {AI : LocAinf l P} (ht : LocTied l P AI) (K LL : FinExt l) (T : Lt K LL)
    (hc : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1)
    (hc0 : Nat.card (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥(K0 K)) (hT : IsCrys (P.PD K) T.ρ)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR)
    (hι : ∀ c, ι (τ c) = algebraMap ↥K.1 P.R.BdR c) (τ₀ : ↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)
    (hτ : τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) = τ₀) :
    (∀ (r : ℕ) (d : Fin r → T.V ⊗[ℚ_[l]] P.R.B) (b : Fin r → P.R.BdR), (∀ a, d a ∈ DcrisL (P.PD K) T.ρ τ₀) →
      LinearIndependent ↥LL.1 d →
      ∑ a, mulVR T (b a) (ιV (P.PD K) (LL := ↥LL.1) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0) ∧
    (∀ d ∈ DcrisL (P.PD K) T.ρ τ₀, ∀ a : ℤ,
      ιV (P.PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt (P.PD K) T τ a ↔
      ιV (P.PD K) (LL := ↥LL.1) (V := T.V) d ∈ compKer T ι ⊔ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a) ∧
    (∀ w ∈ DdRE (P.PD K) T.ρ τ, ∃ d ∈ DcrisL (P.PD K) T.ρ τ₀,
      ιV (P.PD K) (LL := ↥LL.1) (V := T.V) d - w ∈ others (P.PD K) T τ) ∧
    finrank ↥LL.1 ↥(DcrisL (P.PD K) T.ρ τ₀) = finrank ↥LL.1 T.V := by
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have hdim := (GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ ht K LL T.V T.ρ).1 hc0 hT τ₀
  have hle := ddR_le ht K LL T hc hc0 hT τ
  rw [hτ] at hle
  rw [Nat.card_eq_fintype_card] at hc
  have hspan := GlobalTheory.Per.DeRhamSpan.tied_deRham_span l _ _ ht K LL T.V T.ρ
    (GlobalTheory.Per.CrisDR.isDR_of_isCrys l _ _ ht K LL T.V T.ρ hT).1
  haveI := finite_DcrisL (P.PD K) T.ρ hT τ₀
  haveI : IsDomain P.R.BdR := (GlobalTheory.RegularRing.isField_of_tied ht).isDomain
  exact ⟨indep (P.PD K) T τ ι hι _ hdim hle hspan,
    fun d hd a => filAt_iff (P.PD K) T hc τ ι hι a (mem_FilV_local P K LL T τ ι hι a) τ₀ d hd,
    exists_lift (P.PD K) T τ _ hle, hdim⟩
end Local
end GlobalTheory.NL.CompD
end
end
section
noncomputable section
namespace GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
section Local
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) {K : FinExt l} {s : ℕ}
  {LL : FinExt l} (h : Good K s LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
  (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1)
set_option maxHeartbeats 1000000
theorem mid_iff (ht : LocTied l P AI) (hT : IsCrys (P.PD K) T.ρ) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (hpt : GlobalTheory.NL.Pt H h i ζ τ) : SpanAt (H.W K s LL h) T i ζ τ ↔ CoeffAt (H.W K s LL h) T i ζ τ := by
  have hl : l.Prime := Fact.out
  haveI : CharZero ↥LL.1 := algebraRat.charZero _
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := (P.PD K).finK₀
  haveI : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  obtain ⟨hζ, hτ, ι, hι⟩ := GlobalTheory.NL.Points.pt_props H h i ζ τ hpt
  obtain ⟨c1, -, c3, -⟩ := GlobalTheory.NL.CompD.component_tied ht K LL T (GlobalTheory.NL.Points.card_emb h K.1 h.2.2.1)
    (GlobalTheory.NL.Points.card_emb h (K0 K) (GlobalTheory.NL.Points.unramifiedSubfield_le_cyclotomicExt K s)) hT τ ι hι.2.2 _ hτ
  exact spanAt_iff _ T i ζ hT τ (by rwa [P.PD_p, H.W_s])
    (GlobalTheory.NL.WDiv.root_integral LL (pow_pos hl.pos s) hζ.pow_eq_one) ι hι.2.2 c1 c3
end Local
end GlobalTheory.LevelCompare
end
end
section
noncomputable section
namespace GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
section Local
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) {K : FinExt l} {s : ℕ}
  {LL : FinExt l} (h : Good K s LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
  (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1)
set_option maxHeartbeats 1000000
theorem upToLevel_iff (ht : LocTied l P AI) (hT : IsCrys (P.PD K) T.ρ) :
    p4 (H.W K s LL h) (GlobalTheory.NL.Pt H h) T ↔ UpToLevel H h T := by
  haveI : CharZero ↥LL.1 := algebraRat.charZero _
  refine (coeffForm_iff_spans _ T hT _ fun i ζ τ => mid_iff H h T i ζ ht hT τ).trans ?_
  rw [P.PD_p, H.W_s]
  refine forall₂_congr fun i ζ => and_congr_right' ⟨fun g τ hτ => g _ ((pt_iff H h i ζ _).2 ⟨τ, hτ, rfl⟩), ?_⟩
  intro g τ hτ
  obtain ⟨τs, h1, rfl⟩ := (pt_iff H h i ζ _).1 hτ
  exact g τs h1
end Local
end GlobalTheory.LevelCompare
end
end
section
noncomputable section
namespace GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
theorem coeffForm_iff_latticeAtLevels (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (C : CmpOf D.loc D.locA HW F) :
    P4 D HW F C ↔ ∀ (l : ℕ) [Fact l.Prime], LatticeAtLevels l (D.loc l) (D.locA l) (HW l) (F l) (C l) := by
  constructor
  · intro g l _
    exact (latticeAtLevels_iff_upToLevel (HW l) (C l)).2 fun K s LL h T hT =>
      (upToLevel_iff (HW l) h T (D.locT l) hT).1 (g l K s LL h T hT)
  · intro g l _ K s LL h T hT
    exact (upToLevel_iff (HW l) h T (D.locT l) hT).2
      ((latticeAtLevels_iff_upToLevel (HW l) (C l)).1 (g l) K s LL h T hT)
end GlobalTheory.LevelCompare
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
set_option maxHeartbeats 1000000
theorem component : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) = W.emb i → (∀ (r : ℕ) (d : Fin r → T.V ⊗[ℚ_[l]] (D.loc l).R.B) (b : Fin r → (D.loc l).R.BdR), (∀ a, d a ∈ Di (HW l) h T i) → LinearIndependent ↥LL.1 d → ∑ a, mulVR T (b a) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0) ∧ (∀ d ∈ Di (HW l) h T i, ∀ a : ℤ, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt ((D.loc l).PD K) T τ a ↔ ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) a) ∧ (∀ w ∈ DdRE ((D.loc l).PD K) T.ρ τ, ∃ d ∈ Di (HW l) h T i, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d - w ∈ ⨆ (τ' : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (_ : τ' ≠ τ), DdRE ((D.loc l).PD K) T.ρ τ') ∧ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) = Module.finrank ↥LL.1 T.V := by
  intro D HW l _ K s LL h W T hT i ζ τ ι hC hτ
  obtain ⟨-, -, -, hc, hc0⟩ := Points.points D HW l K s LL h
  exact component_tied (D.locT l) K LL T hc hc0 hT τ ι hC.2.2 _ hτ
end GlobalTheory.NL.CompD
end
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.NL.LatFil
set_option maxHeartbeats 1600000
theorem lat_eq_fil : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let _W := (HW l).W K s LL h; let _E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ, Pt (HW l) h i ζ τ → ∀ f : ℤ → T.V ⊗[ℚ_[l]] (D.loc l).R.B, f ∈ Lat C h T i ζ ↔ (∃ m : ℤ, ∀ k < m, f k = 0) ∧ ∀ k : ℤ, f k ∈ Di (HW l) h T i ∧ ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (f k) ∈ FilAt ((D.loc l).PD K) T τ (-k) := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ τ hpt f
  obtain ⟨hprim, hτ, ι, hcomp⟩ := (@GlobalTheory.NL.Points.points D HW l _ K s LL h).2.1 i ζ τ hpt
  have hfull := GlobalTheory.T.wach_expansions_span_full_lattice D HW F Cm l K s LL h T hT i ζ hprim
  have hgr := @GlobalTheory.NL.GradedLat.graded_of_level_le D HW F Cm l _ K s LL h T hT i ζ hprim.pow_eq_one hfull
  obtain ⟨nb⟩ := @GlobalTheory.NL.N_basis D HW F l _ K s LL h T hT
  have hgen := ((GlobalTheory.T.wachExpansion_basis_divisibility D HW F Cm l K s LL h T hT i ζ ⟨s, hprim⟩ hfull).2 _ nb).2.1
  obtain ⟨ev, hev, hdiv, htu, ht, sep⟩ := @GlobalTheory.NL.EvdR.exists_ev_dR D l _ K LL s ι
  obtain ⟨Ψ, hΨ0, hΨs, hΨr⟩ := GlobalTheory.T.wach_image_deRham_plus_component_level D HW F Cm l K s LL h T hT i ζ τ ι hcomp
  have hfil := (GlobalTheory.T.deRhamComponent_wachLetter_basis_filtration D HW l K s LL h T hT i ζ τ ι hcomp hτ).2.1
  have anti : Antitone ((D.loc l).PD K).Fil := antitone_int_of_succ_le ((D.loc l).PD K).Fil_anti
  have hι : ∀ c, ι c ∈ ((D.loc l).PD K).Fil 0 := fun c => by
    have h1 := anti (show (0 : ℤ) ≤ ((1 : ℕ) : ℤ) by simp) (hev (PowerSeries.C c) 1)
    have h2 := (hdiv (PowerSeries.C c) 0).2 (by simp)
    simpa using sub_mem h2 h1
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  let bV := Module.finBasis ↥LL.1 T.V
  have hΛ : ∀ g, g ∈ Lat (Cm l) h T i ζ ↔
      ∃ e : Fin _ → PowerSeries ↥LL.1, g = ∑ j, conv (e j) (ex (Cm l) h T i ζ (nb j)) := fun g =>
    ⟨hgen g, fun ⟨e, he⟩ => he ▸ sum_mem fun j _ => Submodule.subset_span ⟨e j, nb j, rfl⟩⟩
  have hD : ∀ g ∈ Lat (Cm l) h T i ζ, ∀ k, g k ∈ Di (HW l) h T i := fun g hg k => by
    obtain ⟨e, rfl⟩ := (hΛ g).1 hg
    rw [Finset.sum_apply]
    exact sum_mem fun j _ => conv_mem _ _ _ (fun r => ((Cm l).C K s LL h).tie.levB_mem T i ζ _ r) k
  obtain ⟨m₀, hm₀⟩ := hfull
  have main : ∀ d ∈ Di (HW l) h T i, ∀ k : ℤ, Pi.single k d ∈ Lat (Cm l) h T i ζ ↔
      ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt ((D.loc l).PD K) T τ (-k) := by
    intro d hd k
    rw [hfil d hd, mem_sup_iff _ T ι bV hι]
    refine single_mem_iff anti ((D.loc l).PD K).Fil_exh sep ((D.loc l).PD K).Fil_mul ht htu ι hι ev hev hdiv
      (finrank_le T)
      (fun α => (crd T ι (bV.coord α)).toAddMonoidHom.comp
        (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V)).toAddMonoidHom)
      (fun α c d => ?_) (ex (Cm l) h T i ζ) (fun x α => crd T ι (bV.coord α) (Ψ x))
      (fun x α => crd_filV _ T ι hι _ _ (hΨ0 x)) (fun z hz => ?_) (fun x a ha α => ?_) nb
      (fun x => ((Cm l).C K s LL h).tie.levB_supp T i ζ x) _ hΛ
      (fun x => Submodule.subset_span ⟨1, x, (conv_one _).symm⟩) d m₀ (fun k hk => hm₀ _ (fun r => ?_) fun r hr => ?_) k
    · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, crd_smul]
    · obtain ⟨m, b, x, hb, hx⟩ := hΨs _ (sum_tmul_mem_filV _ T bV 0 z hz)
      refine ⟨m, b, x, hb, fun α => ?_⟩
      have := crd_compKer T ι (bV.coord α) hx
      rw [map_sub, crd_sum_tmul, map_sum, sub_eq_zero] at this
      simpa only [crd_mulVR] using this
    · obtain ⟨c, hc⟩ := hΨr x a ha
      refine ⟨c, fun M => ?_⟩
      have := crd_sup _ T ι hι (bV.coord α) _ (hc M)
      rw [map_sub, map_sum] at this
      simp only [crd_mulVR] at this
      exact this
    · by_cases hr : r = k
      · rw [hr, Pi.single_eq_same]; exact hd
      · rw [Pi.single_eq_of_ne hr]; exact zero_mem _
    · exact Pi.single_eq_of_ne (by omega) _
  rw [hgr f]
  refine and_congr_right fun _ => forall_congr' fun k => ⟨fun hk => ?_, fun hk => (main _ hk.1 k).2 hk.2⟩
  have hd : f k ∈ Di (HW l) h T i := by simpa using hD _ hk k
  exact ⟨hd, (main _ hd k).1 hk⟩
end GlobalTheory.NL.LatFil
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.NL.LowLevel
set_option maxHeartbeats 1000000
theorem expansions_low_and_pullback : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → (∀ (i : Let K) (ζ : ↥LL.1), (∃ m : ℕ, ζ ^ (((D.loc l).PD K).p ^ m) = 1) → PowerSeries.constantCoeff (W.lev i ζ W.X) = 0 → (∀ (x : ↥(W.N T)) (k : ℤ), W.levN T i ζ ((letE i : AA K LL) • x) k ∈ (Di (HW l) h T i).map (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V)) ∧ (k < 0 → W.levN T i ζ x k = 0)) ∧ Submodule.span ↥LL.1 (Set.range fun x : ↥(W.N T) => W.levN T i ζ ((letE i : AA K LL) • x) 0) = (Di (HW l) h T i).map (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V))) ∧ ∀ (i : Let K) (ζ : ↥LL.1) τ, Pt (HW l) h i ζ τ → (∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ), W.levN T i ζ ⟨_, hk⟩ j ∈ (Di (HW l) h T i).map (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V)) ∧ (j < k → W.levN T i ζ ⟨_, hk⟩ j = 0)) ∧ Submodule.span ↥LL.1 {w | ∃ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T), w = W.levN T i ζ ⟨_, hk⟩ k} = (Di (HW l) h T i).map (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V)) := by
  intro D HW F Cm l _ K s LL h W E C T hT
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have hstd : ∀ (i : Let K) (ζ : ↥LL.1), ζ ^ (l ^ (s - 1)) = 1 →
      Std (Di (HW l) h T i) (latSpan (ex C h T i ζ)) := GlobalTheory.T.wachLattice_expansions_std_below_level D HW F Cm l K s LL h T hT
  refine ⟨fun i ζ hζ hX => ?_, fun i ζ τ hτ => ?_⟩
  · have hm : ζ ^ (l ^ hζ.choose) = 1 := by
      have := hζ.choose_spec
      rwa [show ((D.loc l).PD K).p ^ hζ.choose = l ^ hζ.choose from congrArg (· ^ _) hp] at this
    have hl := GlobalTheory.NL.lev_at_root_of_unity D HW l K s LL h i ζ (exists_primitive Fact.out hm)
    exact low_span (fun x => (letE i : AA K LL) • x) (W.levN T i ζ) (ex C h T i ζ) _
      (W.lev i ζ (letE i)) hl.2.1 (W.levN_smul T i ζ (letE i))
      ((C.C K s LL h).tie.levN_eq T i ζ) (hstd i ζ (hl.2.2.2.2.1.1 hX))
  · have hprim : IsPrimitiveRoot ζ (l ^ s) :=
      ((GlobalTheory.NL.Points.points D HW l K s LL h).2.1 i ζ τ hτ).1
    have hl := GlobalTheory.NL.lev_at_root_of_unity D HW l K s LL h i ζ ⟨s, hprim⟩
    have hφ : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ),
        ex C h T i ζ ⟨_, hk⟩ j = conv ((W.lev i ζ W.Q) ^ k) (fun j => (l : ↥LL.1) ^ j •
          φVB ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex C h T (i - 1) (ζ ^ l) x j)) j := by
      intro x k hk j
      have h1 := (C.C K s LL h).tie.levB_φ T hT i ζ ⟨s, by rw [hp]; exact hprim⟩ x k hk j
      rw [map_pow, hp] at h1
      exact h1
    exact pullback_span (P := fun (x : ↥(W.N T)) k => W.Q ^ k • W.φD T x ∈ W.N T)
      (fun _ _ hk => ⟨_, hk⟩) (W.levN T i ζ) (ex C h T i ζ) (ex C h T (i - 1) (ζ ^ l)) _ _ _ _
      (hl.2.2.2.1 hprim).1 ((C.C K s LL h).tie.levN_eq T i ζ) ((C.C K s LL h).tie.levB_mem T i ζ)
      (hstd (i - 1) (ζ ^ l) (pow_pow_pred h.1 hprim)) hφ
      ((GlobalTheory.T.crystallineFrobenius_bijOn_letters_directSum D HW l K s LL h T hT).1 i).surjOn (fun x => W.N_φ T x x.2)
end GlobalTheory.NL.LowLevel
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.LowLevel
set_option maxHeartbeats 1000000
theorem expansions_low_and_pullback_record : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → (∀ (i : Let K) (ζ : ↥LL.1), (∃ m : ℕ, ζ ^ (((D.loc l).PD K).p ^ m) = 1) → PowerSeries.constantCoeff (W.lev i ζ W.X) = 0 → (∀ (x : ↥(W.N T)) (k : ℤ), W.levN T i ζ ((letE i : AA K LL) • x) k ∈ ιDi W T i ∧ (k < 0 → W.levN T i ζ x k = 0)) ∧ Submodule.span ↥LL.1 (Set.range fun x : ↥(W.N T) => W.levN T i ζ ((letE i : AA K LL) • x) 0) = ιDi W T i) ∧ ∀ (i : Let K) (ζ : ↥LL.1) τ, ptK D.loc HW h i ζ τ → (∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ), W.levN T i ζ ⟨_, hk⟩ j ∈ ιDi W T i ∧ (j < k → W.levN T i ζ ⟨_, hk⟩ j = 0)) ∧ Submodule.span ↥LL.1 {w | ∃ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T), w = W.levN T i ζ ⟨_, hk⟩ k} = ιDi W T i :=
  expansions_low_and_pullback
end GlobalTheory.NL.LowLevel
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.LatLevel
set_option maxHeartbeats 20000000
theorem lattice_at_level : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F), P4 D HW F Cm := by
  intro D HW F Cm l _ K s LL h T hT
  have hP4a := GlobalTheory.NL.LowLevel.expansions_low_and_pullback_record D HW F Cm l K s LL h T hT
  unfold p4
  refine ⟨hP4a.1, fun i ζ τ hpt => ⟨hP4a.2 i ζ τ hpt, ?_, ?_⟩⟩
  · intro x k
    have hmem : ex (Cm l) h T i ζ ((letE i : AA K LL) • x) ∈ Lat (Cm l) h T i ζ :=
      Submodule.subset_span ⟨1, _, (LowLevel.conv_one _).symm⟩
    have hk := ((LatFil.lat_eq_fil D HW F Cm l K s LL h T hT i ζ τ hpt _).1 hmem).2 k
    rw [((Cm l).C K s LL h).tie.levN_eq]
    exact ⟨Submodule.mem_map_of_mem hk.1, hk.2⟩
  · intro k w hw
    obtain ⟨hprim, hτ, ι, hcomp⟩ := (GlobalTheory.NL.Points.points D HW l K s LL h).2.1 i ζ τ hpt
    have hC := GlobalTheory.NL.CompD.component D HW l K s LL h T hT i ζ τ ι hcomp hτ
    have hw' : w ∈ DdRE ((D.loc l).PD K) T.ρ τ ⊓ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (-k) := hw
    obtain ⟨d, hd, hdw⟩ := hC.2.2.1 w (Submodule.mem_inf.1 hw').1
    have hdF : ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt ((D.loc l).PD K) T τ (-k) := by
      have e1 : ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d =
          w + (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d - w) := by abel
      rw [e1]
      exact Submodule.add_mem_sup hw hdw
    have hlat := LatFil.lat_eq_fil D HW F Cm l K s LL h T hT i ζ τ hpt
    have hsingle : (Pi.single k d : ℤ → T.V ⊗[ℚ_[l]] (D.loc l).R.B) ∈ Lat (Cm l) h T i ζ := by
      refine (hlat _).2 ⟨⟨k, fun r hr => Pi.single_eq_of_ne hr.ne _⟩, fun r => ?_⟩
      by_cases hr : r = k
      · subst hr
        simp only [Pi.single_eq_same]
        exact ⟨hd, hdF⟩
      · rw [Pi.single_eq_of_ne hr, map_zero]
        exact ⟨zero_mem _, zero_mem _⟩
    have hfull := GlobalTheory.T.wach_expansions_span_full_lattice D HW F Cm l K s LL h T hT i ζ hprim
    obtain ⟨nb⟩ := @GlobalTheory.NL.N_basis D HW F l _ K s LL h T hT
    have hli := GlobalTheory.T.wachExpansion_basis_divisibility D HW F Cm l K s LL h T hT i ζ ⟨s, hprim⟩ hfull
    obtain ⟨e, he⟩ := (hli.2 _ nb).2.1 _ hsingle
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ, ∀ j, ∀ r : ℤ, r < -(a₀ : ℤ) → ex (Cm l) h T i ζ (nb j) r = 0 := by
      choose m hm using fun j => ((Cm l).C K s LL h).tie.levB_supp T i ζ (nb j)
      refine ⟨∑ j, (-m j).toNat, fun j r hr => hm _ _ ?_⟩
      have := Finset.single_le_sum (f := fun j => (-m j).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k < (m : ℤ) - a₀ := ⟨(k + a₀ + 1).toNat, by omega⟩
    have hwd := (GlobalTheory.NL.WDiv.weierstrass_dense D HW l K s LL h).2.2.2 i ζ hprim
    choose a c hc0 hca _ using fun j => hwd (e j) m
    have t1 : ∀ j, c j • ((HW l).W K s LL h).lev i ζ (a j) =
        PowerSeries.C (c j) * ((HW l).W K s LL h).lev i ζ (a j) := fun j => PowerSeries.smul_eq_C_mul _ _
    have hca' : ∀ j, PowerSeries.X ^ m ∣ PowerSeries.C (c j) * ((HW l).W K s LL h).lev i ζ (a j) - e j :=
      fun j => by rw [← t1 j]; exact hca j
    haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
    haveI : IsFractionRing ↥(OL LL) ↥LL.1 :=
      integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ↥(OL LL))
      (Finset.univ : Finset (Fin _)) c
    choose o ho using fun j => hb j (Finset.mem_univ j)
    have ho' : ∀ j, algebraMap ↥(OL LL) ↥LL.1 (b : ↥(OL LL)) * c j = algebraMap ↥(OL LL) ↥LL.1 (o j) :=
      fun j => (Algebra.smul_def _ _).symm.trans (ho j).symm
    have hb0 : algebraMap ↥(OL LL) ↥LL.1 (b : ↥(OL LL)) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    let x : ↥(((HW l).W K s LL h).N T) := ∑ j, (algebraMap ↥(OL LL) (AA K LL) (o j) * a j) • nb j
    have hx : ∀ r, ex (Cm l) h T i ζ x r =
        ∑ j, conv (((HW l).W K s LL h).lev i ζ (algebraMap ↥(OL LL) (AA K LL) (o j) * a j)) (ex (Cm l) h T i ζ (nb j)) r := by
      intro r
      show ((Cm l).C K s LL h).tie.levB T i ζ (∑ j, (algebraMap ↥(OL LL) (AA K LL) (o j) * a j) • nb j) r = _
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrFun (hli.1 _ _) r
    have hkey : ∀ r : ℤ, r < (m : ℤ) - a₀ →
        algebraMap ↥(OL LL) ↥LL.1 (b : ↥(OL LL)) • (Pi.single k d : ℤ → T.V ⊗[ℚ_[l]] (D.loc l).R.B) r =
          ex (Cm l) h T i ζ x r := by
      intro r hr
      rw [he, hx, Finset.sum_apply]
      refine Finset.smul_sum.trans (Finset.sum_congr rfl fun j _ => ?_)
      have hlev : ((HW l).W K s LL h).lev i ζ (algebraMap ↥(OL LL) (AA K LL) (o j) * a j) =
          PowerSeries.C (algebraMap ↥(OL LL) ↥LL.1 (o j)) * ((HW l).W K s LL h).lev i ζ (a j) := by
        letI : Algebra ↥(OL LL) (PowerSeries ↥LL.1) := MvPowerSeries.instAlgebra
        have hcom := (((HW l).W K s LL h).lev i ζ).commutes (o j)
        rw [map_mul, hcom, PowerSeries.algebraMap_apply]
      exact (approx_step (algebraMap ↥(OL LL) ↥LL.1 (b : ↥(OL LL))) (c j) _ (e j)
        (((HW l).W K s LL h).lev i ζ (a j)) (ex (Cm l) h T i ζ (nb j)) a₀ m (ha₀ j) (hca' j) (ho' j) r hr).trans
        (congrArg (fun p => conv p (ex (Cm l) h T i ζ (nb j)) r) hlev.symm)
    have hl1 := (GlobalTheory.NL.lev_at_root_of_unity D HW l K s LL h i ζ ⟨s, hprim⟩).2.1
    have hN1 : ∀ j, ((HW l).W K s LL h).levN T i ζ ((letE i : AA K LL) • x) j =
        ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex (Cm l) h T i ζ x j) := by
      intro j
      rw [((HW l).W K s LL h).levN_smul, hl1]
      exact (congrFun (LowLevel.conv_one (((HW l).W K s LL h).levN T i ζ x)) j).trans
        (((Cm l).C K s LL h).tie.levN_eq T i ζ x j)
    have hc : ∀ j, j ≤ k → (algebraMap ↥(OL LL) ↥LL.1 (b : ↥(OL LL)))⁻¹ •
        ((HW l).W K s LL h).levN T i ζ ((letE i : AA K LL) • x) j =
          ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V)
            ((Pi.single k d : ℤ → T.V ⊗[ℚ_[l]] (D.loc l).R.B) j) := by
      intro j hj
      rw [hN1, ← map_smul, ← hkey j (by omega), inv_smul_smul₀ hb0]
    refine ⟨x, (algebraMap ↥(OL LL) ↥LL.1 (b : ↥(OL LL)))⁻¹, inv_ne_zero hb0, fun j hj => ?_, ?_⟩
    · rw [hc j hj.le, Pi.single_eq_of_ne hj.ne, map_zero]
      exact zero_mem _
    · rw [hc k le_rfl, Pi.single_eq_same]
      exact Submodule.mem_sup_right hdw
end GlobalTheory.NL.LatLevel
end
end
section
noncomputable section
namespace GlobalTheory.SenLines.AllRoots
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.SenLines TensorProduct
theorem exists_isPt {l : ℕ} [Fact l.Prime] {P : LocPrime l} (H : LocHW l P)
    {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL)
    (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1) (hζ : IsPrimitiveRoot ζ (l ^ s)) :
    ∃ τ : ↥(Ks K s) →ₐ[ℚ_[l]] ↥LL.1, H.IsPt h i ζ τ := by
  have hs : 1 ≤ s := h.1
  have hLL := h.2.2.2
  have hprim := zeta_isPrimitiveRoot P hs
  have : NeZero (l ^ s) := ⟨(pow_pos (Fact.out : l.Prime).pos s).ne'⟩
  let Φ : Om l →ₐ[ℚ_[l]] Om l := ((H.W K s LL h).emb i).liftNormal (Om l)
  have hΦ : ∀ x : ↥(K0 K), Φ (x : Om l) = (((H.W K s LL h).emb i x : ↥LL.1) : Om l) := fun x =>
    AlgHom.liftNormal_commutes ((H.W K s LL h).emb i) (Om l) x
  have hζ' : IsPrimitiveRoot (ζ : Om l) (l ^ s) := hζ.map_of_injective (f := LL.1.val) Subtype.val_injective
  obtain ⟨a, -, ha⟩ := (hprim.map_of_injective (f := Φ) Φ.injective).eq_pow_of_pow_eq_one hζ'.pow_eq_one
  rw [← map_pow] at ha
  have hpa : IsPrimitiveRoot (P.ζQ s ^ a) (l ^ s) :=
    IsPrimitiveRoot.of_map_of_injective (f := Φ) (ha ▸ hζ') Φ.injective
  have hconj : IsConjRoot ↥(K0 K) (P.ζQ s ^ a) (P.ζQ s) := by
    unfold IsConjRoot
    rw [GlobalTheory.Cyc.minpoly_unramifiedSubfield_eq_cyclotomic K s hs _ hprim, GlobalTheory.Cyc.minpoly_unramifiedSubfield_eq_cyclotomic K s hs _ hpa]
  obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
  let τ₀ : ↥(Ks K s) →ₐ[ℚ_[l]] Om l := (Φ.comp (σ.restrictScalars ℚ_[l]).toAlgHom).comp (Ks K s).val
  let τ : ↥(Ks K s) →ₐ[ℚ_[l]] ↥LL.1 := τ₀.codRestrict LL.1.toSubalgebra (hLL τ₀)
  have hτ : ∀ y : ↥(Ks K s), ((τ y : ↥LL.1) : Om l) = Φ (σ (y : Om l)) := fun _ => rfl
  refine ⟨τ, fun x y hxy => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
  · rw [hτ, hxy, show σ (x : Om l) = x from σ.commutes x, hΦ]
  · rw [hτ, hy, hσ, ha]
end GlobalTheory.SenLines.AllRoots
end
end
section
noncomputable section
namespace GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
section Local
open GlobalTheory.AdmLoc
set_option maxHeartbeats 1000000
theorem exists_lines {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P}
    {E : LocFon l P AI H} {C : LocCmpT l P AI H E} (hT : LocTied l P AI)
    (h4 : GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.LatticeAtLevels l P AI H E C) {K LL : FinExt l} (hA : CaseA K LL)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) {n : ℕ} (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Fin n → ℤ)
    (hc : CrysWith (P.PD K) (H.W K 1 LL hA.2.2).emb T.ρ fun i => Finset.univ.val.map (U i))
    (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1) (hζ : IsPrimitiveRoot ζ l) :
    ∃ d : Fin n → T.V ⊗[ℚ_[l]] P.R.BdR, LinearIndependent ↥LL.1 d ∧
      SpanIsLines ((H.W K 1 LL hA.2.2).levN T i ζ) (U i) d ↥LL.1 ∧
      phiNlev (H.W K 1 LL hA.2.2) T i ζ = shiftSer 0 (Submodule.span ↥LL.1 (Set.range d)) := by
  obtain ⟨τ, hpt⟩ := AllRoots.exists_isPt H hA.2.2 i ζ (by rwa [pow_one])
  have hbij : Function.Bijective (algebraMap ↥(K0 K) ↥K.1) :=
    ⟨(algebraMap ↥(K0 K) ↥K.1).injective, fun x => ⟨⟨x.1, x.2, hA.1 x.2⟩, rfl⟩⟩
  have hτ : (resEmb hA.2.2 τ).comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) =
      (H.W K 1 LL hA.2.2).emb i := AlgHom.ext fun x => hpt.1 x _ rfl
  let e : ↥(K0 K) ≃ₐ[ℚ_[l]] ↥K.1 := AlgEquiv.ofBijective (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) hbij
  have hcard : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = Module.finrank ℚ_[l] ↥K.1 := by
    rw [← Nat.card_congr (e.arrowCongr AlgEquiv.refl), ← Nat.card_eq_of_bijective _ (H.W K 1 LL hA.2.2).emb_bij,
      Nat.card_zmod, e.toLinearEquiv.finrank_eq]
  obtain ⟨hdr, hspan⟩ := GlobalTheory.Per.CrisDR.isDR_of_isCrys l P AI hT K LL T.V T.ρ hc.1
  have hfil := GlobalTheory.Per.DdREqDcris.FildR_eq (P.PD K) T.ρ hbij.2
    (GlobalTheory.Per.DdREqDcris.map_Dcris_eq (P.PD K) T.ρ hbij.2 hspan) (resEmb hA.2.2 τ)
  rw [hτ] at hfil
  have hr := (GlobalTheory.Per.LetterDim.tied_letter_component_finrank l P AI hT K LL T.V T.ρ).2 hcard hdr
    (resEmb hA.2.2 τ)
  have := (GlobalTheory.Per.TiedDdR.ddR_finrank_le l P AI hT K LL T.V T.ρ).1
  have : FiniteDimensional ↥LL.1 ↥(DdRE (P.PD K) T.ρ (resEmb hA.2.2 τ)) :=
    Submodule.finiteDimensional_of_le (S₂ := DdR (P.PD K) T.ρ) inf_le_left
  have hexh : ∀ x ∈ DdRE (P.PD K) T.ρ (resEmb hA.2.2 τ), ∃ a, x ∈ FildR (P.PD K) T.ρ (resEmb hA.2.2 τ) a :=
    fun x hx => (GlobalTheory.Per.FilCount.filV_exhaustive (P.PD K) (LL := ↥LL.1) x).imp fun a ha => ⟨hx, ha⟩
  obtain ⟨u, d, hu, hd, hs⟩ := GlobalTheory.Per.Sen.adapted_basis_jumps (DdRE (P.PD K) T.ρ (resEmb hA.2.2 τ))
    (FildR (P.PD K) T.ρ (resEmb hA.2.2 τ)) (Finset.univ.val.map (U i)) _ hr
    (fun a b hab => inf_le_inf_left _ (GlobalTheory.Per.FilCount.filV_antitone (P.PD K) hab)) (fun a => inf_le_left) hexh
    (fun x hx => GlobalTheory.Cmp.JumpDict.filV_sep (P.PD K) (LL := ↥LL.1) x fun a => (hx a).2)
    (hc.2 i _ fun x => congrArg (fun f => f x) hτ)
  have hn : Module.finrank ↥LL.1 T.V = n := by simpa using congrArg Multiset.card hu
  subst hn
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq hu.symm
  have hs' : ∀ a, FildR (P.PD K) T.ρ (resEmb hA.2.2 τ) a =
      Submodule.span ↥LL.1 ((d ∘ σ) '' {k | a ≤ U i k}) := fun a => by
    rw [hs a, Set.image_comp]
    congr 2
    ext k
    constructor
    · intro hk
      exact ⟨σ.symm k, by simpa [← hσ] using hk, σ.apply_symm_apply k⟩
    · rintro ⟨k', hk', rfl⟩
      simpa [hσ] using hk'
  have hF := fun a => GlobalTheory.Per.FilLetUnram.toDR_FilLet (H.W K 1 LL hA.2.2) T i _ a hbij.2 hτ (hfil a)
  have h5 := (h4 K 1 LL hA.2.2 T hc.1 i ζ).2.1 τ hpt
  refine ⟨d ∘ σ, hd.comp _ σ.injective, SplitFil.spanIsLines_of_graded _ _ _ _
    ((H.W K 1 LL hA.2.2).levN_supp T i ζ) hs' (h5.2.trans (congrArg _ (funext hF))), h5.1.trans (congrArg _ ?_)⟩
  exact toDR_Dlet_eq (H.W K 1 LL hA.2.2) T i _ hbij.2 hτ hF _ _ hs'
end Local
end GlobalTheory.WachRoots
end
end
section
noncomputable section
namespace GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
section Series
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]
theorem matrices_of_lines {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] (lev : A →+* F⟦X⟧)
    (L : N →+ (ℤ → M)) {n : ℕ} (b : Module.Basis (Fin n) A N) (U : Fin n → ℤ) (hU : ∀ a, 0 ≤ U a) (d : Fin n → M)
    (hd : LinearIndependent F d) (hL : ∀ a x, L (a • x) = serAct (lev a) (L x)) (hS : SpanIsLines L U d F)
    (φ : N → N) (hφ : ∀ y, ∃ a : Fin n → A, φ y = ∑ k, a k • φ (b k))
    (hS' : SpanIsLines (fun y => L (φ y)) (fun _ => 0) d F)
    (P Γ : Mx A n n) (hP : ∀ k, φ (b k) = ∑ m, P m k • b m) (χ : F) (hχ : χ ≠ 0)
    (hΓ : ∀ k (j : ℤ), L (∑ m, Γ m k • b m) j = χ ^ j • L (b k) j) :
    ∃ G H : (Mx F⟦X⟧ n n)ˣ,
      P.map lev = (G : Mx F⟦X⟧ n n) * Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat) * (H : Mx F⟦X⟧ n n) ∧
      Γ.map lev * ((G : Mx F⟦X⟧ n n) * Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat)).map (rescale χ) =
        (G : Mx F⟦X⟧ n n) * Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat) := by
  classical
  set T : Mx F⟦X⟧ n n := Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat) with hT
  have hex : ∀ x : N, ∃ c : Fin n → F⟦X⟧, L x = lines U d c := fun x =>
    (hS (L x)).mp ⟨1, fun _ => x, fun _ => 1, by simp [serAct_one]⟩
  choose e he using hex
  have hinj := lines_injective U hd
  let E : Mx F⟦X⟧ n n := Matrix.of fun j k => e (b k) j
  have hE : ∀ a : Fin n → A, e (∑ m, a m • b m) = E.mulVec fun m => lev (a m) := fun a => by
    apply hinj
    rw [← he, map_sum]
    simp only [hL, he, serAct_lines]
    rw [← lines_sum]
    congr 1
    funext j
    simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hEu : IsUnit E := by
    refine Matrix.mulVec_surjective_iff_isUnit.1 fun c => ?_
    obtain ⟨s, x, f, h⟩ := (hS (lines U d c)).mpr ⟨c, rfl⟩
    refine ⟨∑ j, f j • fun m => lev (b.repr (x j) m), hinj ?_⟩
    rw [h, Matrix.mulVec_sum, lines_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, ← hE, b.sum_repr, ← serAct_lines, ← he]
  have hφe : ∀ a : Fin n → A, e (∑ k, a k • φ (b k)) = (E * P.map lev).mulVec fun m => lev (a m) := fun a => by
    have : ∑ k, a k • φ (b k) = ∑ m, (P.mulVec a m) • b m := by
      simp only [hP, Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    rw [this, hE, ← Matrix.mulVec_mulVec]
    congr 1
    funext m
    exact RingHom.map_mulVec lev P a m
  have h1 : ∀ k, ∃ c, (E * P.map lev).mulVec (Pi.single k 1) = T.mulVec c := fun k => by
    obtain ⟨c, hc⟩ := (hS' (L (φ (b k)))).mp ⟨1, fun _ => b k, fun _ => 1, by simp [serAct_one]⟩
    refine ⟨c, hinj ?_⟩
    have h2 := hφe (Pi.single k 1)
    rw [show (∑ m, (Pi.single k 1 : Fin n → A) m • φ (b m)) = φ (b k) by simp [Pi.single_apply],
      show (fun m => lev ((Pi.single k 1 : Fin n → A) m)) = Pi.single k 1 by
        funext m; simp [Pi.single_apply, apply_ite lev]] at h2
    rw [← h2, ← he, hc, ← lines_zero_eq U hU]
    rfl
  have h2 : ∀ k, ∃ c, T.mulVec (Pi.single k 1) = (E * P.map lev).mulVec c := fun k => by
    obtain ⟨s, x, f, h⟩ := (hS' (lines (fun _ => 0) d (Pi.single k 1))).mpr ⟨_, rfl⟩
    choose a ha using hφ
    refine ⟨∑ j, f j • fun m => lev (a (x j) m), hinj ?_⟩
    rw [← lines_zero_eq U hU, h, Matrix.mulVec_sum, lines_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, ← hφe, ← ha, ← serAct_lines, ← he]
  choose c1 hc1 using h1
  choose c2 hc2 using h2
  have e1 : E * P.map lev = T * Matrix.of fun j k => c1 k j := by
    ext1 j k
    have := congrFun (hc1 k) j
    rw [Matrix.mulVec_single_one] at this
    exact this
  have e2 : T = (E * P.map lev) * Matrix.of fun j k => c2 k j := by
    ext1 j k
    have := congrFun (hc2 k) j
    rw [Matrix.mulVec_single_one] at this
    exact this
  have hH : (Matrix.of fun j k => c1 k j : Mx F⟦X⟧ n n) * (Matrix.of fun j k => c2 k j) = 1 := by
    rw [e1, mul_assoc] at e2
    ext1 j k
    have := congrFun (congrFun e2 j) k
    rw [hT, Matrix.diagonal_mul, ← mul_one (Matrix.diagonal _), Matrix.diagonal_mul] at this
    exact (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this).symm
  have hHu : IsUnit (Matrix.of fun j k => c1 k j : Mx F⟦X⟧ n n) := IsUnit.of_mul_eq_one _ hH
  have e3 : E * Γ.map lev = Matrix.diagonal (fun j => C (χ ^ (-U j))) * E.map (rescale χ) := by
    ext1 j k
    have h3 : (E * Γ.map lev) j k = e (∑ m, Γ m k • b m) j := by rw [hE]; rfl
    rw [h3, Matrix.diagonal_mul]
    ext m
    have := coeff_eq_of_apply U hd (e (∑ m, Γ m k • b m)) (e (b k)) (χ ^ ((m : ℤ) - U j)) (m - U j)
      (by rw [← he, ← he, hΓ]) j
    rw [sub_add_cancel, zc_nat, zc_nat] at this
    rw [this, coeff_C_mul, Matrix.map_apply, coeff_rescale, sub_eq_add_neg, zpow_add₀ hχ, zpow_natCast]
    simp only [E, Matrix.of_apply]
    ring
  obtain ⟨G, hG⟩ := hEu
  refine ⟨G⁻¹, hHu.unit, ?_, ?_⟩
  · rw [IsUnit.unit_spec, mul_assoc, ← e1, ← hG, Units.inv_mul_cancel_left]
  · rw [eq_comm, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hG, e3, mul_assoc, ← Matrix.map_mul, ← hG,
      Units.mul_inv_cancel_left, hT, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    rw [rescale_C_X_pow, ← mul_assoc, ← map_mul, ← zpow_natCast, Int.toNat_of_nonneg (hU j), ← zpow_add₀ hχ]
    simp
end Series
end GlobalTheory.WachRoots
end
end
section
noncomputable section
namespace GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {f : ℕ}
    (W : LocWach PD LL O v f) (T : LocLat G Qp LL O) (i : ZMod f) (ζ : LL)
theorem matrices_at [CharZero LL] {n : ℕ} (b : Module.Basis (Fin n) (LetA O f) ↥(W.N T)) (U : Fin n → ℤ)
    (hU : ∀ a, 0 ≤ U a) (d : Fin n → T.V ⊗[Qp] BdR) (hd : LinearIndependent LL d)
    (hζ : IsPrimitiveRoot ζ (PD.p ^ W.s)) (hS : SpanIsLines (W.levN T i ζ) U d LL)
    (hS' : phiNlev W T i ζ = shiftSer 0 (Submodule.span LL (Set.range d))) (γ : W.Gam) (P Γ : Mx (LetA O f) n n)
    (hP : ∀ k, W.φD T (b k : W.DD T) = ∑ m, P m k • (b m : W.DD T))
    (hΓ : ∀ k, W.γD T γ (b k : W.DD T) = ∑ m, Γ m k • (b m : W.DD T)) (χ : LL) (hχ : χ ≠ 0)
    (hγ : ∀ (x : ↥(W.N T)) (j : ℤ), W.levN T i ζ ⟨_, W.N_Γ T γ x x.2⟩ j = χ ^ j • W.levN T i ζ x j) :
    ∃ G H : (Mx LL⟦X⟧ n n)ˣ,
      P.map (W.lev i ζ) =
        (G : Mx LL⟦X⟧ n n) * Matrix.diagonal (fun a => (X : LL⟦X⟧) ^ (U a).toNat) * (H : Mx LL⟦X⟧ n n) ∧
      Γ.map (W.lev i ζ) *
          ((G : Mx LL⟦X⟧ n n) * Matrix.diagonal (fun a => (X : LL⟦X⟧) ^ (U a).toNat)).map (rescale χ) =
        (G : Mx LL⟦X⟧ n n) * Matrix.diagonal (fun a => (X : LL⟦X⟧) ^ (U a).toNat) := by
  have h1 : ∀ y : ↥(W.N T), W.φD T y = ∑ k, W.φA (b.repr y k) • W.φD T (b k : W.DD T) := fun y => by
    conv_lhs => rw [← b.sum_repr y]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, φD_smulA]
  have h2 : ∀ y : ↥(W.N T), W.φD T y ∈ W.N T := fun y => by
    rw [h1]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    rw [hP]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (b m).2
  obtain ⟨w, hw, hQ⟩ := ((GlobalTheory.NL.LevPt.lev_values W i ζ ⟨_, hζ⟩).2.2.1 hζ).1
  rw [phiNlev_eq W T i ζ (fun y => ⟨_, h2 y⟩) (fun _ => rfl) hw hQ, shiftSer_eq_graded] at hS'
  refine matrices_of_lines (W.lev i ζ).toRingHom (W.levN T i ζ) b U hU d hd
    (fun a x => funext (W.levN_smul T i ζ a x)) hS (fun y => ⟨_, h2 y⟩)
    (fun y => ⟨fun k => W.φA (b.repr y k), Subtype.ext ?_⟩)
    (SplitFil.spanIsLines_of_graded _ _ d _ (fun y => W.levN_supp T i ζ _) (fun _ => rfl) hS') P Γ
    (fun k => Subtype.ext ?_) χ hχ fun k j => ?_
  · simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1 y
  · simpa only [Submodule.coe_sum, Submodule.coe_smul] using hP k
  · rw [← hγ]
    refine congrArg (fun z => W.levN T i ζ z j) (Subtype.ext ?_)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using (hΓ k).symm
end Generic
end GlobalTheory.WachRoots
end
end
section
noncomputable section
namespace GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open NumberField Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing
set_option maxHeartbeats 1000000
theorem frame_at_root : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (n : ℕ) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Fin n → ℤ) (γ : ((HW l).W K 1 LL hA.2.2).Gam) (b : Module.Basis (Fin n) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N T)) (N : Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) n ↥(OL LL)) (u c : ℤ_[l]) (ζ : ↥(OL LL)) (jj : PowerSeries ↥(OL LL) →+* PowerSeries ↥LL.1), GlobalTheory.AdmLoc.CrysWith ((D.loc l).PD K) ((HW l).W K 1 LL hA.2.2).emb T.ρ (fun i => Finset.univ.val.map (U i)) → (∀ i a, 0 ≤ U i a) → IsFrame ((HW l).W K 1 LL hA.2.2) T γ b N → (((HW l).W K 1 LL hA.2.2).χΓ γ : ↥(OL LL)) = algebraMap ℤ_[l] ↥(OL LL) u → u = 1 + (l : ℤ_[l]) * c → IsPrimitiveRoot ζ l → IsExpAt (OL LL).val.toRingHom ζ jj → ∀ i, ∃ G H : (Mx (PowerSeries ↥LL.1) n n)ˣ, (N.P i).map (fun y => jj (inc l ↥(OL LL) y)) = (G : Mx (PowerSeries ↥LL.1) n n) * Matrix.diagonal (fun a => (X : PowerSeries ↥LL.1) ^ (U i a).toNat) * (H : Mx (PowerSeries ↥LL.1) n n) ∧ ((1 + (X : PowerSeries ↥(OL LL)) • N.D i).map (fun y => jj (inc l ↥(OL LL) y))) * ((G : Mx (PowerSeries ↥LL.1) n n) * Matrix.diagonal (fun a => (X : PowerSeries ↥LL.1) ^ (U i a).toNat)).map (rescale ((OL LL).val.toRingHom (algebraMap ℤ_[l] ↥(OL LL) u))) = (G : Mx (PowerSeries ↥LL.1) n n) * Matrix.diagonal (fun a => (X : PowerSeries ↥LL.1) ^ (U i a).toNat) := by
  intro D HW F Cm l _ K LL hA T n U γ b N u c ζ jj hc hU hfr hχ hu hζ hj i
  haveI : CharZero ↥LL.1 := algebraRat.charZero _
  have hζ' : IsPrimitiveRoot (ζ : ↥LL.1) l := hζ.map_of_injective (f := (OL LL).val) Subtype.val_injective
  obtain ⟨d, hd, hS, hS'⟩ := exists_lines (D.locT l)
    ((LevelCompare.coeffForm_iff_latticeAtLevels D HW F Cm).1 (GlobalTheory.NL.LatLevel.lattice_at_level D HW F Cm) l)
    hA T U hc i ζ hζ'
  have hv : ((1 : ℕ) : WithTop ℚ) ≤ (D.loc l).v LL (algebraMap ↥(OL LL) ↥LL.1
      (((HW l).W K 1 LL hA.2.2).χΓ γ : ↥(OL LL)) - ((1 : ℕ) : ↥LL.1)) := by
    have h0 : 0 ≤ (D.loc l).v LL (algebraMap ↥(OL LL) ↥LL.1 (algebraMap ℤ_[l] ↥(OL LL) c)) :=
      ((D.loc l).v_O LL _).2 (algebraMap ℤ_[l] ↥(OL LL) c).2
    rw [hχ, hu, map_add, map_add, map_one, map_one, Nat.cast_one, Nat.cast_one, add_sub_cancel_left, map_mul, map_mul,
      map_natCast, map_natCast, AddValuation.map_mul, (D.loc l).v_l]
    exact le_add_of_nonneg_right h0
  obtain ⟨G, H, h1, h2⟩ := matrices_at ((HW l).W K 1 LL hA.2.2) T i (ζ : ↥LL.1) b (U i) (hU i) d hd
    (by rwa [(D.loc l).PD_p, (HW l).W_s, pow_one]) hS hS' γ
    (Matrix.of fun m k i => inc l ↥(OL LL) (N.P i m k))
    (Matrix.of fun m k i => inc l ↥(OL LL) ((1 + (X : (↥(OL LL))⟦X⟧) • N.D i) m k)) hfr.2.1 hfr.2.2.1
    (algebraMap ↥(OL LL) ↥LL.1 (((HW l).W K 1 LL hA.2.2).χΓ γ : ↥(OL LL)))
    ((((HW l).W K 1 LL hA.2.2).χΓ γ).isUnit.map _).ne_zero fun x k => by
      have h1 := ((Cm l).C K 1 LL hA.2.2).tie.levB_Γ T hc.1 γ i ζ ζ 1 1
        (by rwa [(D.loc l).PD_p, pow_one]) hv (pow_one _).symm x (((HW l).W K 1 LL hA.2.2).N_Γ T γ x x.2) k
      have h2 := ((Cm l).C K 1 LL hA.2.2).tie.levN_eq T i ζ ⟨_, ((HW l).W K 1 LL hA.2.2).N_Γ T γ x x.2⟩ k
      have h3 := ((Cm l).C K 1 LL hA.2.2).tie.levN_eq T i ζ x k
      exact h2.trans (((congrArg _ h1).trans (LinearMap.map_smul _ _ _)).trans (congrArg _ h3.symm))
  have key := lev_eq_exp ((HW l).W K 1 LL hA.2.2) i ζ hζ' jj hj
  rw [hχ] at h2
  refine ⟨G, H, Eq.trans ?_ h1, Eq.trans (congrArg₂ (· * ·) ?_ rfl) h2⟩
  · ext1 m k
    exact (key fun i => inc l ↥(OL LL) (N.P i m k)).symm
  · ext1 m k
    exact (key fun i => inc l ↥(OL LL) ((1 + (X : (↥(OL LL))⟦X⟧) • N.D i) m k)).symm
end GlobalTheory.WachRoots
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
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (n : ℕ) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Fin n → ℤ) (γ : ((HW l).W K 1 LL hA.2.2).Gam) (b : Module.Basis (Fin n) (LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) ↥(((HW l).W K 1 LL hA.2.2).N T)) (N : Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) n ↥(OL LL)) (u c : ℤ_[l]) (ζ : ↥(OL LL)) (jj : PowerSeries ↥(OL LL) →+* PowerSeries ↥LL.1), GlobalTheory.AdmLoc.CrysWith ((D.loc l).PD K) ((HW l).W K 1 LL hA.2.2).emb T.ρ (fun i => Finset.univ.val.map (U i)) → (∀ i a, 0 ≤ U i a) → IsFrame ((HW l).W K 1 LL hA.2.2) T γ b N → (((HW l).W K 1 LL hA.2.2).χΓ γ : ↥(OL LL)) = algebraMap ℤ_[l] ↥(OL LL) u → u = 1 + (l : ℤ_[l]) * c → IsPrimitiveRoot ζ l → IsExpAt (OL LL).val.toRingHom ζ jj → ∀ i, ∃ G H : (Mx (PowerSeries ↥LL.1) n n)ˣ, (N.P i).map (fun y => jj (inc l ↥(OL LL) y)) = (G : Mx (PowerSeries ↥LL.1) n n) * Matrix.diagonal (fun a => (X : PowerSeries ↥LL.1) ^ (U i a).toNat) * (H : Mx (PowerSeries ↥LL.1) n n) ∧ ((1 + (X : PowerSeries ↥(OL LL)) • N.D i).map (fun y => jj (inc l ↥(OL LL) y))) * ((G : Mx (PowerSeries ↥LL.1) n n) * Matrix.diagonal (fun a => (X : PowerSeries ↥LL.1) ^ (U i a).toNat)).map (rescale ((OL LL).val.toRingHom (algebraMap ℤ_[l] ↥(OL LL) u))) = (G : Mx (PowerSeries ↥LL.1) n n) * Matrix.diagonal (fun a => (X : PowerSeries ↥LL.1) ^ (U i a).toNat) := by
  first | exact @GlobalTheory.WachRoots.frame_at_root | exact GlobalTheory.WachRoots.frame_at_root | (intros; apply GlobalTheory.WachRoots.frame_at_root <;> assumption)
