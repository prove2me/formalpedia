-- Prove2me | solution 1 for GlobalTheory.T.normalisedFamily_nonzeroThetaVectors_numberField
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:37:22.915991+00:00
-- url     : https://prove2.me/submissions/723718c0-588f-496a-9129-bd615c73da02

import Mathlib
import Definitions.hex_58.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyNonzeroThetaVectorsNumberField
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_01.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyNonzeroThetaVectorsNumberFieldStatement
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Theorems.hex_16.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_vector_bound_link
import Theorems.hex_ca.hex_99.Thm_Formalism_L2_Pj_unramBridge_holds
import Theorems.hex_a8.hex_95.Thm_GlobalTheory_AdLat_cap_fv_add
import Theorems.hex_59.hex_fd.Thm_GlobalTheory_AdLat_cap_fv_mem
import Theorems.hex_4c.hex_43.Thm_GlobalTheory_AdLat_cap_fv_nsmul
import Theorems.hex_e3.hex_f9.Thm_GlobalTheory_AdLat_exists_adelic_matrix_of_tower
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_AdLat_lim_nsmul_cancel
import Theorems.hex_8b.hex_78.Thm_GlobalTheory_AlgTranslate_coefIn_translate
import Theorems.hex_44.hex_9a.Thm_GlobalTheory_ConjSeries_taylor_fnConj
import Theorems.hex_2b.hex_e6.Thm_GlobalTheory_CurveAlgebraic_integral_j_and_algebraic_data
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_63.hex_a3.Thm_GlobalTheory_EntireTaylor_hasSum_taylor_mono
import Theorems.hex_af.hex_6d.Thm_GlobalTheory_EvenThetaTorsion_algebraicTaylor_torsionTranslate_evenTheta_alt
import Theorems.hex_6f.hex_b1.Thm_GlobalTheory_FourthRootStd_mem_iff
import Theorems.hex_b6.hex_cc.Thm_GlobalTheory_FourthRootStd_span_range_emb4_eq_top
import Theorems.hex_7b.hex_ce.Thm_GlobalTheory_FourthRootStd_stdOK
import Theorems.hex_b7.hex_3d.Thm_GlobalTheory_FourthRootStd_up
import Theorems.hex_62.hex_bb.Thm_GlobalTheory_GenusLatCompare_span_smul_le_iff
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_HeckeVal_inc_mem_iff
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_IdealIdele_exists_idele_generator
import Theorems.hex_7b.hex_21.Thm_GlobalTheory_IdealIdele_exists_idem
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_bf.hex_41.Thm_GlobalTheory_InertSign_ThSp_smul
import Theorems.hex_2d.hex_ab.Thm_GlobalTheory_InertSign_delta_ne_zero
import Theorems.hex_f2.hex_a9.Thm_GlobalTheory_IntAdeleComplete_integral_separated_complete
import Theorems.hex_8e.hex_0e.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_Cl_iterated_mem
import Theorems.hex_6c.hex_9e.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_Cl_prod
import Theorems.hex_52.hex_96.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_Root4_deriv
import Theorems.hex_13.hex_0b.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_Root4_val_mem
import Theorems.hex_98.hex_84.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_TA_comb
import Theorems.hex_a2.hex_65.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_TA_iop
import Theorems.hex_a6.hex_1b.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_alg_of_span
import Theorems.hex_9b.hex_6b.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_heisenbergOp_standardVacuum_prod
import Theorems.hex_67.hex_5d.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_kappa_mem
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_la_le_sat
import Theorems.hex_ba.hex_f4.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_sd_std
import Theorems.hex_74.hex_cd.Thm_GlobalTheory_Mem_Col2_ThetaVec_mem_stdLat
import Theorems.hex_b1.hex_4b.Thm_GlobalTheory_Mem_Col2_WeilVac_thMM_spec
import Theorems.hex_23.hex_7c.Thm_GlobalTheory_Mem_Col2_WeilVac_thZero_mem
import Theorems.hex_7d.hex_76.Thm_GlobalTheory_MomT_FromComb_chiFac_mem
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_NormSum_AdLattice_star_eq_conj
import Theorems.hex_ea.hex_a7.Thm_GlobalTheory_NormSum_VacMove_inc_int
import Theorems.hex_33.hex_1f.Thm_GlobalTheory_NormSum_VacMove_sgA_mem
import Theorems.hex_e2.hex_b6.Thm_GlobalTheory_NormSum_VacMove_sgA_sgA
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws
import Theorems.hex_11.hex_2e.Thm_GlobalTheory_ProdThetaConj_taylor_const_mul
import Theorems.hex_48.hex_fd.Thm_GlobalTheory_ProdThetaConj_tsum_taylor_mono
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
import Theorems.hex_3c.hex_dc.Thm_GlobalTheory_T_exists_lift_hermitianIsometryModLevel_selfDual
import Theorems.hex_83.hex_c4.Thm_GlobalTheory_T_unitaryGroup_weak_approximation_at_primes
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_f5.hex_d5.Thm_GlobalTheory_ThetaAlgebraic_differentiable_U1
import Theorems.hex_08.hex_2f.Thm_GlobalTheory_ThetaAlgebraic_hom_mem
import Theorems.hex_01.hex_6f.Thm_GlobalTheory_ThetaAlgebraic_iteratedDeriv_mem
import Theorems.hex_7a.hex_ad.Thm_GlobalTheory_ThetaAlgebraic_sat_of_nsmul
import Theorems.hex_b5.hex_9a.Thm_GlobalTheory_ThetaAlgebraic_sqrt_nat_mem
import Theorems.hex_3e.hex_f8.Thm_GlobalTheory_ThetaAlgebraic_taylor_algebraic
import Theorems.hex_75.hex_fa.Thm_GlobalTheory_ThetaConj_cj_of_mem
import Theorems.hex_2d.hex_cf.Thm_GlobalTheory_ThetaConj_cmTheta_taylorCoeff_algebraic_and_conjugate
import Theorems.hex_b4.hex_53.Thm_GlobalTheory_ThetaConj_lamConj_eq_self
import Theorems.hex_85.hex_eb.Thm_GlobalTheory_ThetaConj_taylor_mul
import Theorems.hex_0f.hex_f4.Thm_GlobalTheory_ThetaConj_useConj_all
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_ThetaLevels_levels_closed
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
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
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.Mem.Col2.JetAlgebraic
section Vacuum
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaAlgebraic Formalism.L2.Th1 GlobalTheory.Mem.Col2 Classical
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
theorem thetaVector_fourthPower_algebraicGerm (hC : Crv D cc δ) : Root4 B.thMM := by
  have hS := GlobalTheory.FourthRootStd.stdOK B hC.1 hC.2
  obtain ⟨⟨h1, h2⟩, -⟩ := WeilVac.thMM_spec B hS
  refine ⟨h1.1.contDiff, ?_⟩
  have hG : admG1 D := (GlobalTheory.InducedType.induced_type D).1
  have hlat := (GlobalTheory.CurveLattice.lattice_of_curve D hG cc δ hC).1
  have hσ : Differentiable ℂ (sgStar (lamOf D cc δ)) := (GlobalTheory.OddTheta.sgStar_laws _ hlat).1.1
  have hth := GlobalTheory.EvenThetaTorsion.algebraicTaylor_torsionTranslate_evenTheta_alt (lamOf D cc δ) hlat
    (fun x hx => ⟨differentiable_U1 _ _ hσ, (GlobalTheory.ThetaConj.cmTheta_taylorCoeff_algebraic_and_conjugate D cc δ hC).1 x hx⟩) (B.ω₀ / 2)
    (fun h => hS.half ((GlobalTheory.FourthRootStd.mem_iff B _).2 h)) B.t0.1
  obtain ⟨N, hN, hup⟩ := GlobalTheory.FourthRootStd.up B
  change Gen _ (H.tens4 B.thMM)
  rw [h2]
  have hfin : Finite _ := Nat.finite_of_card_ne_zero hS.idx₁
  have := Fintype.ofFinite (↥(H.imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (H.pow4 B.lamM)) ⧸
    (H.stdLat B.L (Fin 4 × D.what₂.Tau)).addSubgroupOf (H.imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (H.pow4 B.lamM)))
  refine Gen.mul _ _ (Gen.const _ (kappa_mem B)) ?_
  unfold H.kernel4 H.inter
  simp only [finsum_eq_sum_of_fintype, heisenbergOp_standardVacuum_prod]
  refine Gen.mul _ _ (Gen.const _ (inv_mem (sqrt_nat_mem _))) (Gen.sum _ _ fun q _ => Gen.mul _ _ (Gen.const _ ?_) (Gen.prod _ _ fun k _ => ?_))
  · rcases hS.betaSemi.1 _ (Quotient.out q).2 with h | h
    · exact h ▸ one_mem _
    · exact h ▸ neg_mem (one_mem _)
  · have hx := hth (((Quotient.out q).1 : Fin 4 × D.what₂.Tau → ℂ) k) ⟨N, hN, by
      have := (ThetaVec.mem_stdLat B.L).1 (hup _ (Quotient.out q).2) k
      rw [← GlobalTheory.FourthRootStd.mem_iff B]
      simpa using this⟩
    refine Gen.lin _ hx.1.1 (iteratedDeriv_mem hx.1.2)
      (LinearMap.toContinuousLinearMap ((LinearMap.proj k).comp B.gC.toLinearMap)) fun w => ?_
    refine alg_of_span (GlobalTheory.FourthRootStd.emb4 D) (fun y i => hom_mem _ _) (GlobalTheory.FourthRootStd.span_range_emb4_eq_top D)
      ((LinearMap.proj k).comp B.gC.toLinearMap) (fun y => ?_) w
    change B.gC (fun w => embT D w.2 (y w.1)) k ∈ Qbar
    rw [B.gC_spec]
    exact hom_mem _ _
end Vacuum
end GlobalTheory.Mem.Col2.JetAlgebraic
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2.JetAlgebraic
section Vacuum
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaAlgebraic Formalism.L2.Th1 GlobalTheory.Mem.Col2 Classical
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
theorem thZero_coefIn (hC : Crv D cc δ) (N N' : ℕ) : CoefIn D (B.thZero N N') Qbar := by
  let S : Set (VC D N N' → ℂ) := {G | ∃ i j f, Root4 f ∧ G = fun z => f (col D i j z)}
  have hcl : Cl S (B.thZero N N') := by
    change Cl S fun z => ∏ i, ∏ j, B.thMM (col D i j z)
    refine Cl.prod _ (fun i z => ∏ j, B.thMM (col D i j z)) fun i _ => ?_
    refine Cl.prod _ (fun j z => B.thMM (col D i j z)) fun j _ => Cl.base _ ?_
    exact ⟨i, j, _, thetaVector_fourthPower_algebraicGerm B hC, rfl⟩
  intro α
  refine div_mem (Cl.iterated_mem (v := coordV D) ?_ ?_ ?_ _ hcl _) (prod_mem fun k _ => natCast_mem _ _)
  · rintro _ ⟨i, j, f, hf, rfl⟩
    exact hf.1.comp (col D i j).contDiff
  · rintro _ ⟨i, j, f, hf, rfl⟩
    simpa using hf.val_mem
  · rintro _ ⟨i, j, f, hf, rfl⟩ k
    refine ⟨i, j, _, hf.deriv ⟨col D i j (coordV D k), fun τ => ?_⟩, ?_⟩
    · change coordV D k τ i j ∈ Qbar
      unfold coordV
      split_ifs
      exacts [one_mem _, zero_mem _]
    · funext y
      have := ((hf.1.differentiable (by simp) _).hasFDerivAt.comp y (col D i j).hasFDerivAt).fderiv
      rw [show (fun z => f (col D i j z)) = f ∘ col D i j from rfl, this]
      rfl
end Vacuum
end GlobalTheory.Mem.Col2.JetAlgebraic
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2.JetAlgebraic
section Vacuum
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaAlgebraic Formalism.L2.Th1 GlobalTheory.Mem.Col2 Classical
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
variable {N N' : ℕ}
theorem ta_thMoved (hC : Crv D cc δ) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (hL : SD D L) (hL' : SD D L') : TA cc δ (B.thMoved N N' L L') := by
  have hm := WeilVac.thZero_mem B (GlobalTheory.FourthRootStd.stdOK B hC.1 hC.2) N N'
  have h0 : TA cc δ (B.thZero N N') := ⟨hm.1, fun x hx =>
    GlobalTheory.AlgTranslate.coefIn_translate D cc δ hC N N' _ _ (sd_std D N) (sd_std D N') _ hm (thZero_coefIn B hC N N') x hx⟩
  exact (h0.iop hC _ _ (la_le_sat hC hL (sd_std D N'))).iop hC _ _ (la_le_sat hC hL hL')
end Vacuum
end GlobalTheory.Mem.Col2.JetAlgebraic
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace GlobalTheory.ThLoc.Alg
theorem algTAll : Formalism.L2.KerInert.AlgTAll := by
  intro D cc δ B χ hcc hδ hχ N N' L L' hA t ht α
  have hC : StandardLatticesGL3.Crv D cc δ := ⟨hcc, hδ⟩
  have hT := GlobalTheory.Mem.Col2.JetAlgebraic.ta_thMoved B hC hA.2.2.1 hA.2.2.2
  have h := (GlobalTheory.Mem.Col2.JetAlgebraic.TA.comb (cc := cc) (δ := δ) (Finset.univ : Finset Unit)
    (fun _ => Base.chiFac χ N N' L L') (fun _ => B.thMoved N N' L L')
    (fun _ => GlobalTheory.MomT.FromComb.chiFac_mem hχ hA) (fun _ => hT)).2
  have e : (fun z => ∑ _a ∈ (Finset.univ : Finset Unit), Base.chiFac χ N N' L L' * B.thMoved N N' L L' z) =
      B.eNat χ N N' L L' := by
    funext z
    simp [Base.eNat]
  rw [e] at h
  obtain ⟨a, ha, hat⟩ := ht
  exact h t (GlobalTheory.ThetaAlgebraic.sat_of_nsmul ha
    (GlobalTheory.Mem.Col2.JetAlgebraic.la_le_sat hC hA.2.2.1 hA.2.2.2 hat)) α
end GlobalTheory.ThLoc.Alg
end
end
section
namespace GlobalTheory.ThLoc
theorem algTAll : Formalism.L2.KerInert.AlgTAll := GlobalTheory.ThLoc.Alg.algTAll
end GlobalTheory.ThLoc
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
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
theorem GlobalTheory.ColNorms.familyVectors : GlobalTheory.ColNorms.FamilyVectors := by
  intro D cc δ B χ _ _ hc hδ hχ _ N N' L L' hA
  obtain ⟨h1, h2⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.vector_bound_link D cc hc δ hδ B χ hχ N N' L L' hA
  refine ⟨h1, h2, ?_⟩
  obtain ⟨χ', e, -, hv, -⟩ := GlobalTheory.TrueTheta.exists_family_of_curve D cc δ ⟨hc, hδ⟩
  obtain ⟨e1, e2, M, hM, hC⟩ := hv N N' L L' hA
  obtain ⟨c, hcE⟩ := (GlobalTheory.ThetaLine.theta_line D (GlobalTheory.InducedType.induced_type D).1 cc δ ⟨hc, hδ⟩ N N' _
    (Or.inr ⟨_, _, hA.2.2.1, hA.2.2.2, rfl⟩)).1 _ h1 _ e1 e2
  have hE : B.eNat χ N N' L L' = fun z => c * e N N' L L' z := hcE
  have hQ : ∀ α, Formalism.MainNotions.TaylorLogMetric.taylor D (B.eNat χ N N' L L') α ∈ Qbar := by
    intro α
    have := GlobalTheory.ThLoc.algTAll D cc δ B χ hc hδ hχ N N' L L' hA 0 ⟨1, one_pos, by simpa using zero_mem _⟩ α
    have hU : U D B.tor 0 (B.eNat χ N N' L L') = B.eNat χ N N' L L' := by
      funext z; simp [U, Hf]
    rwa [hU] at this
  have ht : ∀ α, Formalism.MainNotions.TaylorLogMetric.taylor D (B.eNat χ N N' L L') α = c * Formalism.MainNotions.TaylorLogMetric.taylor D (e N N' L L') α := fun α => by
    rw [hE, GlobalTheory.ProdThetaConj.taylor_const_mul e1.1]
  obtain ⟨α, hα⟩ : ∃ α, Formalism.MainNotions.TaylorLogMetric.taylor D (e N N' L L') α ≠ 0 := by
    by_contra h
    push_neg at h
    apply e2
    funext z
    rw [← GlobalTheory.ProdThetaConj.tsum_taylor_mono D e1.1 z]
    simp [h]
  have hMQ : ∀ x ∈ M, x ∈ Qbar := fun x hx => mem_algebraicClosure_iff.2
    (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : M)))
  have hcQ : c ∈ Qbar := by
    have : c = Formalism.MainNotions.TaylorLogMetric.taylor D (B.eNat χ N N' L L') α / Formalism.MainNotions.TaylorLogMetric.taylor D (e N N' L L') α := by rw [ht, mul_div_cancel_right₀ _ hα]
    rw [this]
    exact div_mem (hQ α) (hMQ _ (hC α))
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff.1 hcQ).isIntegral
  refine ⟨M ⊔ IntermediateField.adjoin ℚ {c}, IntermediateField.finiteDimensional_sup _ _, fun β => ?_⟩
  rw [ht]
  exact mul_mem ((le_sup_right : IntermediateField.adjoin ℚ {c} ≤ _) (IntermediateField.subset_adjoin ℚ {c} (Set.mem_singleton _)))
    ((le_sup_left : M ≤ _) (hC β))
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

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.ColNorms.FamilyVectors := by
  first | exact @GlobalTheory.ColNorms.familyVectors | exact GlobalTheory.ColNorms.familyVectors | (intros; apply GlobalTheory.ColNorms.familyVectors <;> assumption)
