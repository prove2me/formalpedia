-- Prove2me | solution 1 for GlobalTheory.Mass.TotalMass.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:18:55.326486+00:00
-- url     : https://prove2.me/submissions/23f4834d-58b2-47b4-a948-8a7ff31b643f

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FewOrbitsSubspacesHermitianLatticeDiscriminant
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassIntegralLatticesDiscriminantOrderLe
import Definitions.hex_ef.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassLatticesOrbitsSubspacesSharpExponent
import Theorems.hex_04.hex_3b.Thm_GlobalTheory_Mass_TotalMass_count_sets
import Theorems.hex_f8.hex_c8.Thm_GlobalTheory_Mass_TotalMass_space_mass
import Theorems.hex_f5.hex_2c.Thm_GlobalTheory_Mass_TotalMass_real_eq
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5d.hex_8b.Thm_GlobalTheory_MassOrth_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_04.hex_82.Thm_GlobalTheory_Mass_FewOrbits_main
import Theorems.hex_91.hex_ce.Thm_GlobalTheory_Mass_FewOrbits_nondeg
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Mass_GenusOrb_main
import Theorems.hex_05.hex_81.Thm_GlobalTheory_Mass_LocWitt_Rel_trans
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Mass_LocWitt_main
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_Mass_MaxExists_main
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mass_MaxGenus_main
import Theorems.hex_4f.hex_ae.Thm_GlobalTheory_Mass_OrbFib_key
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mass_OrbMono_main
import Theorems.hex_d4.hex_54.Thm_GlobalTheory_Mass_SameBad_main
import Theorems.hex_2f.hex_2e.Thm_GlobalTheory_Mass_SameBad_nondeg_of_PD
import Theorems.hex_9d.hex_dc.Thm_GlobalTheory_Mass_SpaceMass_PD_of_ortho
import Theorems.hex_a8.hex_9d.Thm_GlobalTheory_Mass_SpaceMass_main
import Theorems.hex_44.hex_09.Thm_GlobalTheory_Mass_SpaceMass_nondeg_of_PD
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_MaxLatDet_main
import Theorems.hex_59.hex_77.Thm_GlobalTheory_MaxLatLam_main
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_MaxLatStruct_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_67.hex_3b.Thm_GlobalTheory_T_definite_hermitian_isometric_of_same_bad_primes
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_T_exists_maximal_integralHermitianLattice_orthonormal_maximal
import Theorems.hex_20.hex_c7.Thm_GlobalTheory_T_hermitianGenusMass_eq_orbitStabilizerMass
import Theorems.hex_e0.hex_1f.Thm_GlobalTheory_T_witt_extension_totally_definite_hermitian
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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



set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.TotalMass
namespace GlobalTheory.Mass.TotalMass
theorem _root_.solution : MaxMass → ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → PD h → (∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (k : W →ₗ⋆[K] W →ₗ[K] K), k.IsSymm → PD k → (∃ L : Submodule (𝓞 K) W, Submodule.IsLattice K L ∧ IsUnimodular k L) → ∃ I : Submodule (𝓞 K) W, IsOrthoLattice k I (Module.finrank K W)) → ∀ j : ℕ, 1 ≤ j → ∀ (V₁ : Type) [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁] (h₁ : V₁ →ₗ⋆[K] V₁ →ₗ[K] K) (I₁ : Submodule (𝓞 K) V₁), h₁.IsSymm → IsOrthoLattice h₁ I₁ j → ∀ de : ℕ, 1 ≤ de → ∃ s : Finset (Submodule K V), (∀ U ∈ s, Module.finrank K U = j) ∧ (∀ U : Submodule K V, Module.finrank K U = j → (latsDisc (R := 𝓞 K) (hRes h U) (de ^ 2)).Nonempty → ∃ U₀ ∈ s, ∃ g : isom h, g • U₀ = U) ∧ ∑ U ∈ s, orbMass (isom (hRes h U)) (latsDisc (R := 𝓞 K) (hRes h U) (de ^ 2)) ≤ ENNReal.ofReal (mass h₁ I₁ * (de : ℝ) ^ j * (de : ℝ) ^ (2 + Real.logb 2 (fDeg K))) := by
  intro hMM K V _ _ _ _ _ _ _ _ h hK hs hp hL j hj V₁ _ _ _ _ _ h₁ I₁ hs₁ hI₁ de hde
  obtain ⟨witt, res⟩ := GlobalTheory.T.witt_extension_totally_definite_hermitian K V h hK hs hp
  choose! T hT1 hT2 using count_sets K
  have hc : 0 < mass h₁ I₁ := by
    have hp' := SpaceMass.PD_of_ortho h₁ hK I₁ _ hI₁
    obtain ⟨-, -, ho'⟩ := GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K V₁ h₁ hK hs₁ (SpaceMass.nondeg_of_PD h₁ hp')
    exact (GlobalTheory.T.hermitianGenusMass_eq_orbitStabilizerMass K V₁ h₁ hK hs₁ hp' I₁ (ho' I₁ _ hI₁).1).2.1
  set L : ℝ := Real.logb 2 (Module.finrank ℚ K) with hLdef
  have hLf : L = 1 + Real.logb 2 (fDeg K) := by
    have := hK.1
    have e : Module.finrank ℚ K = 2 * fDeg K := by
      rw [IsTotallyComplex.finrank, fDeg, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
    have hf : (fDeg K : ℝ) ≠ 0 := by
      have := Module.finrank_pos (R := ℚ) (M := K)
      have : fDeg K ≠ 0 := by omega
      exact_mod_cast this
    rw [hLdef, e]
    push_cast
    rw [Real.logb_mul (by norm_num) hf, Real.logb_self_eq_one (by norm_num)]
  let Q : ℕ × Finset (Ideal (𝓞 K)) → Submodule K V → Prop := fun p U => Module.finrank K U = j ∧
    ∃ M : Submodule (𝓞 K) U, IsMaxLat (hRes h U) M ∧ badP (hRes h U) M = p.2 ∧
      discN (hRes h U) M = p.1 ^ 2 ∧ p.1 ∣ de
  let f : ℕ × Finset (Ideal (𝓞 K)) → Submodule K V := fun I => if hI : ∃ U, Q I U then hI.choose else ⊥
  have hf : ∀ I, (∃ U, Q I U) → Q I (f I) := fun I hI => by
    simp only [f, dif_pos hI]
    exact hI.choose_spec
  let A : Finset (ℕ × Finset (Ideal (𝓞 K))) :=
    ((Finset.Icc 1 de).sigma T).map ⟨fun x => (x.1, x.2), by
      rintro ⟨a, b⟩ ⟨c, d⟩ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl⟩
  refine ⟨(A.filter fun I => ∃ U, Q I U).image f, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hU
    exact (hf I (Finset.mem_filter.1 hI).2).1
  · rintro U hU ⟨N, hN, hNn⟩
    obtain ⟨-, hsU, hpU, -⟩ := res U
    have hnU := FewOrbits.nondeg _ hpU
    obtain ⟨M, hM, hNM⟩ := (GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K U (hRes h U) hK hsU hnU).1 N hN
    obtain ⟨hbf, hdisc, -, hloc⟩ := GlobalTheory.MaxLatStruct.main K U (hRes h U) hK hsU hnU M hM
    obtain ⟨hi0, hd⟩ := (GlobalTheory.Mass.DiscOrder.main K U (hRes h U) hK hsU hnU N hN).2.2.1 M hM.1 hNM
    set S := hbf.toFinset with hS
    set d := ∏ P ∈ S, qIn P with hdd
    have hgood : ∀ P ∈ S, P.IsMaximal ∧ 2 ≤ qIn P ∧ Ideal.absNorm P = qIn P ^ 2 := fun P hP =>
      have hP' := hbf.mem_toFinset.1 hP
      ⟨hP'.1, (hloc P hP').2.1, (hloc P hP').2.2.1⟩
    have hnorm : discN (hRes h U) M = d ^ 2 := by
      rw [hdisc, finprod_mem_eq_finite_toFinset_prod _ hbf, hdd, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun P hP => (hgood P hP).2.2
    have hdvd : d ∣ de := by
      rw [hNn, hnorm] at hd
      exact (Nat.pow_dvd_pow_iff two_ne_zero).1 (Dvd.intro _ hd.symm)
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hde
    have hQ : ∃ U, Q (d, S) U := ⟨U, hU, M, hM, by simp [hS], hnorm, hdvd⟩
    have hIS : (d, S) ∈ A.filter fun I => ∃ U, Q I U := by
      refine Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨⟨d, S⟩, Finset.mem_sigma.2
        ⟨Finset.mem_Icc.2 ⟨hd1, Nat.le_of_dvd hde hdvd⟩, hT2 d hd1 S hgood rfl⟩, rfl⟩, hQ⟩
    obtain ⟨hU0, M0, hM0, hI0, -⟩ := hf _ hQ
    refine ⟨f (d, S), Finset.mem_image_of_mem f hIS, ?_⟩
    generalize f (d, S) = U0 at hU0 M0 hM0 hI0
    obtain ⟨-, hsU0, hpU0, -⟩ := res U0
    have hbad : badP (hRes h U0) M0 = badP (hRes h U) M := by
      rw [hI0]; simp [hS]
    obtain ⟨e, he⟩ := GlobalTheory.T.definite_hermitian_isometric_of_same_bad_primes K U0 (hRes h U0) hK hsU0 hpU0 hL U (hRes h U) hsU hpU
      (hU0.trans hU.symm) M0 M hM0 hM hbad
    obtain ⟨g, hg, hge⟩ := witt U0 U e he
    refine ⟨⟨g, hg⟩, ?_⟩
    change gmap g U0 = U
    ext x
    simp only [gmap, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := hge ⟨y, hy⟩
      simp only at this
      change g y ∈ U
      rw [this]
      exact (e _).2
    · intro hx
      refine ⟨(e.symm ⟨x, hx⟩ : U0), (e.symm ⟨x, hx⟩).2, ?_⟩
      change g _ = x
      rw [hge]
      simp
  · set B : ℝ := mass h₁ I₁ * (de : ℝ) ^ j * (de : ℝ) ^ L with hB
    have hB0 : 0 ≤ B := by positivity
    have key : ∀ p ∈ A.filter fun I => ∃ U, Q I U,
        orbMass (isom (hRes h (f p))) (latsDisc (R := 𝓞 K) (hRes h (f p)) (de ^ 2)) ≤
          ENNReal.ofReal (B / (p.1 : ℝ) ^ L) := by
      intro p hp'
      obtain ⟨hU0, M0, hM0, -, hd, i, hi⟩ := hf _ (Finset.mem_filter.1 hp').2
      generalize f p = U0 at hU0 M0 hM0 hd
      obtain ⟨-, hsU0, hpU0, -⟩ := res U0
      have hi0 : i ≠ 0 := by rintro rfl; omega
      have hd0 : p.1 ≠ 0 := by intro h0; rw [h0] at hi; omega
      have := space_mass hMM K U0 (hRes h U0) hK hsU0 hpU0 (hU0 ▸ hj) V₁ h₁ hs₁ I₁ (hU0 ▸ hI₁) M0 hM0
        (de ^ 2) i hi0 (by rw [hd, hi]; ring)
      rw [hd, hU0, real_eq _ _ _ _ _ hd0 hi0, ← hi] at this
      exact this
    calc _ ≤ ∑ p ∈ A.filter fun I => ∃ U, Q I U,
          orbMass (isom (hRes h (f p))) (latsDisc (R := 𝓞 K) (hRes h (f p)) (de ^ 2)) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => zero_le)
      _ ≤ ∑ p ∈ A.filter fun I => ∃ U, Q I U, ENNReal.ofReal (B / (p.1 : ℝ) ^ L) := Finset.sum_le_sum key
      _ ≤ ∑ p ∈ A, ENNReal.ofReal (B / (p.1 : ℝ) ^ L) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ENNReal.ofReal (∑ p ∈ A, B / (p.1 : ℝ) ^ L) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_map, Finset.sum_sigma]
          calc _ ≤ ∑ _d ∈ Finset.Icc 1 de, B := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd1 := (Finset.mem_Icc.1 hd).1
                have hpos : (0 : ℝ) < (d : ℝ) ^ L := by
                  have : (0 : ℝ) < d := by exact_mod_cast hd1
                  positivity
                change ∑ _S ∈ T d, B / (d : ℝ) ^ L ≤ B
                rw [Finset.sum_const, nsmul_eq_mul]
                calc _ ≤ (d : ℝ) ^ L * (B / (d : ℝ) ^ L) :=
                      mul_le_mul_of_nonneg_right (hT1 d hd1) (by positivity)
                  _ = B := by field_simp
            _ = _ := by
                have : (0 : ℝ) < de := by exact_mod_cast hde
                rw [show 2 + Real.logb 2 (fDeg K) = 1 + L by rw [hLf]; ring, Real.rpow_add this,
                  Real.rpow_one, hB]
                simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
                ring
end GlobalTheory.Mass.TotalMass
