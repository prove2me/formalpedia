-- Prove2me | solution 1 for GlobalTheory.T.prod_gamma_sub_jump_units_annihilates_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:27:07.499206+00:00
-- url     : https://prove2.me/submissions/b6e79576-d242-4bcf-89c3-1201a9c91cc4

import Mathlib
import Definitions.hex_92.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotient
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_19.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotientStatement
import Theorems.hex_a2.hex_4f.Thm_GlobalTheory_Cyc_XX_QQ_properties
import Theorems.hex_ce.hex_f6.Thm_GlobalTheory_DeRhamSplit_mul_mem_DdR
import Theorems.hex_18.hex_3c.Thm_GlobalTheory_ExpImage_EmbFil_emb_mem_fil_zero
import Theorems.hex_48.hex_57.Thm_GlobalTheory_NL_AtZero_chi_gam_zpow_ne_one
import Theorems.hex_8c.hex_59.Thm_GlobalTheory_NL_CompD_act_FilV
import Theorems.hex_e3.hex_37.Thm_GlobalTheory_NL_CompD_act_compKer
import Theorems.hex_4c.hex_5b.Thm_GlobalTheory_NL_CompD_coords_ker
import Theorems.hex_be.hex_68.Thm_GlobalTheory_NL_CompD_coords_mu
import Theorems.hex_9d.hex_a9.Thm_GlobalTheory_NL_CompD_coords_smul
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_NL_CompD_coords_surj
import Theorems.hex_d7.hex_0c.Thm_GlobalTheory_NL_CompD_exists_conj
import Theorems.hex_07.hex_d4.Thm_GlobalTheory_NL_CompD_exists_factor
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_NL_CompD_exists_lift
import Theorems.hex_ca.hex_0d.Thm_GlobalTheory_NL_CompD_exists_part
import Theorems.hex_83.hex_26.Thm_GlobalTheory_NL_CompD_exists_proj
import Theorems.hex_e3.hex_88.Thm_GlobalTheory_NL_CompD_exists_sum
import Theorems.hex_92.hex_c1.Thm_GlobalTheory_NL_CompD_filAt_iff
import Theorems.hex_ff.hex_55.Thm_GlobalTheory_NL_CompD_finite_DcrisL
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_NL_CompD_indep_of_span
import Theorems.hex_21.hex_6b.Thm_GlobalTheory_NL_CompD_iota_mem
import Theorems.hex_e6.hex_ae.Thm_GlobalTheory_NL_CompD_iota_mu
import Theorems.hex_c1.hex_95.Thm_GlobalTheory_NL_CompD_mem_DcrisL
import Theorems.hex_32.hex_72.Thm_GlobalTheory_NL_CompD_mem_DdR
import Theorems.hex_0c.hex_5d.Thm_GlobalTheory_NL_CompD_mem_DdRE
import Theorems.hex_82.hex_bf.Thm_GlobalTheory_NL_CompD_muHom_apply
import Theorems.hex_ee.hex_a3.Thm_GlobalTheory_NL_CompD_mu_FilV
import Theorems.hex_bd.hex_b1.Thm_GlobalTheory_NL_CompD_mu_mem_Dcris
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_NL_CompD_mu_mem_others
import Theorems.hex_6e.hex_99.Thm_GlobalTheory_NL_CompD_mu_mu
import Theorems.hex_36.hex_56.Thm_GlobalTheory_NL_CompD_mu_one
import Theorems.hex_49.hex_ce.Thm_GlobalTheory_NL_CompD_mu_sub
import Theorems.hex_96.hex_1b.Thm_GlobalTheory_NL_CompD_om_mul_mem_Fil
import Theorems.hex_24.hex_8f.Thm_GlobalTheory_NL_CompD_others_le_compKer
import Theorems.hex_52.hex_0c.Thm_GlobalTheory_NL_CycRing_rings_cyclotomic
import Theorems.hex_1a.hex_67.Thm_GlobalTheory_NL_EvdR_exists_ev_dR
import Theorems.hex_42.hex_2f.Thm_GlobalTheory_NL_FullLevel_full_of_span
import Theorems.hex_37.hex_66.Thm_GlobalTheory_NL_GamQ_isUnit_one_add
import Theorems.hex_07.hex_be.Thm_GlobalTheory_NL_GradedLat_ex_gam
import Theorems.hex_65.hex_31.Thm_GlobalTheory_NL_GradedLat_graded_of_level_le
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_1b.hex_ea.Thm_GlobalTheory_NL_KillLevels_Ex_eq
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_NL_KillLevels_aeval_erase
import Theorems.hex_de.hex_78.Thm_GlobalTheory_NL_KillLevels_algebraMap_uU_zpow
import Theorems.hex_2b.hex_d4.Thm_GlobalTheory_NL_KillLevels_exists_jump
import Theorems.hex_3d.hex_e5.Thm_GlobalTheory_NL_KillLevels_kill
import Theorems.hex_5e.hex_80.Thm_GlobalTheory_NL_KillLevels_map_sub_smul
import Theorems.hex_c5.hex_c1.Thm_GlobalTheory_NL_KillLevels_step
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
import Theorems.hex_cb.hex_b0.Thm_GlobalTheory_NL_LevInj_card_emb
import Theorems.hex_cb.hex_90.Thm_GlobalTheory_NL_LevInj_card_eq_rank
import Theorems.hex_ad.hex_56.Thm_GlobalTheory_NL_LevInj_coeff_smul_hahn
import Theorems.hex_39.hex_af.Thm_GlobalTheory_NL_LevInj_conv_C
import Theorems.hex_0c.hex_7e.Thm_GlobalTheory_NL_LevInj_conv_X_pow
import Theorems.hex_7d.hex_8c.Thm_GlobalTheory_NL_LevInj_conv_single
import Theorems.hex_58.hex_29.Thm_GlobalTheory_NL_LevInj_indep_of_span
import Theorems.hex_f7.hex_92.Thm_GlobalTheory_NL_LevInj_lift_smul
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_NL_LevInj_rank_le
import Theorems.hex_dc.hex_8f.Thm_GlobalTheory_NL_Model_ex_mem_Lat
import Theorems.hex_85.hex_30.Thm_GlobalTheory_NL_Model_ex_smul
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
import Theorems.hex_54.hex_ba.Thm_GlobalTheory_NL_PerS_core
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_NL_Points_points
import Theorems.hex_36.hex_39.Thm_GlobalTheory_NL_SandArb_sandwich
import Theorems.hex_09.hex_b6.Thm_GlobalTheory_NL_WDiv_weierstrass_dense
import Theorems.hex_f7.hex_3c.Thm_GlobalTheory_NL_WachModulePoleQuotient_mem_N_iff_of_points
import Theorems.hex_08.hex_b5.Thm_GlobalTheory_NL_lev_at_root_of_unity
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_28.hex_ab.Thm_GlobalTheory_Per_DeRhamSpan_tied_deRham_span
import Theorems.hex_65.hex_94.Thm_GlobalTheory_Per_LetterDim_finite_Dcris
import Theorems.hex_c1.hex_e6.Thm_GlobalTheory_Per_LetterDim_tied_letter_component_finrank
import Theorems.hex_56.hex_59.Thm_GlobalTheory_RegularRing_isField_of_tied
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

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
theorem mu_iota_mem [FiniteDimensional Qp K] [FiniteDimensional Qp K₀]
    (hc : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K) (hc0 : Fintype.card (K₀ →ₐ[Qp] LL) = finrank Qp K₀)
    (τ : K →ₐ[Qp] LL) (k : K) (d : T.V ⊗[Qp] B) (hd : d ∈ Dcris PD T.ρ) :
    mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) d) ∈
      (DcrisL PD T.ρ (τ.comp (IsScalarTower.toAlgHom Qp K₀ K))).map (ιV PD (LL := LL) (V := T.V)) ⊔
        others PD T τ := by
  obtain ⟨y, h1, h2⟩ := exists_sum hc0 _ (mu_mem_Dcris PD T) d hd
  rw [← h1, map_sum, map_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  let N : Submodule LL (T.V ⊗[Qp] BdR) := DdR PD T.ρ ⊓ ⨅ c : K₀,
    LinearMap.ker (mu Qp LL T.V (algebraMap K BdR (algebraMap K₀ K c)) - σ c • LinearMap.id)
  have hN : ∀ x, x ∈ N ↔ x ∈ DdR PD T.ρ ∧
      ∀ c, mu Qp LL T.V (algebraMap K BdR (algebraMap K₀ K c)) x = σ c • x := by
    simp [N, Submodule.mem_iInf, sub_eq_zero]
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_part PD T hc τ N inf_le_left (fun c x hx => by
      rw [hN] at hx ⊢
      refine ⟨GlobalTheory.DeRhamSplit.mul_mem_DdR PD T.ρ c x hx.1, fun c' => ?_⟩
      rw [mu_mu, mul_comm, ← mu_mu, hx.2, map_smul])
    (ιV PD (LL := LL) (V := T.V) (y σ)) (by
      rw [hN]
      exact ⟨iota_mem PD T _ (h2 σ).1, fun c => by rw [← iota_mu, (h2 σ).2, map_smul]⟩)
  by_cases hσ : σ = τ.comp (IsScalarTower.toAlgHom Qp K₀ K)
  · have e : mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) (y σ)) =
        τ k • ιV PD (LL := LL) (V := T.V) (y σ) +
          (mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) (y σ) - z) -
            τ k • (ιV PD (LL := LL) (V := T.V) (y σ) - z)) := by
      rw [map_sub, ((mem_DdRE PD T τ z).1 hz2).2 k, smul_sub]
      abel
    rw [e]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_))
      (Submodule.sub_mem _ (mu_mem_others PD T τ k _ hz3) (Submodule.smul_mem _ _ hz3))
    rw [← hσ, mem_DcrisL]
    exact h2 σ
  · obtain ⟨c, hc⟩ : ∃ c, σ c - τ (algebraMap K₀ K c) ≠ 0 := by
      by_contra h
      push Not at h
      exact hσ (AlgHom.ext fun c => sub_eq_zero.1 (h c))
    have hz : z = 0 := by
      rw [← smul_eq_zero_iff_right hc, sub_smul, ← ((hN z).1 hz1).2 c, ((mem_DdRE PD T τ z).1 hz2).2, sub_self]
    rw [hz, sub_zero] at hz3
    exact Submodule.mem_sup_right (mu_mem_others PD T τ k _ hz3)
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
section Period
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
theorem mem_FilV_of_comp {E : Type} [Field E] [Algebra Qp E] [Algebra K E] [Algebra E BdR]
    [IsScalarTower Qp E BdR] [IsScalarTower K E BdR] [FiniteDimensional Qp LL]
    (hE : Fintype.card (LL →ₐ[Qp] E) = finrank Qp LL) (τ : K →ₐ[Qp] LL) (ι : LL →ₐ[Qp] BdR) (a : ℤ)
    (hFil : ∀ c : E, ∀ b ∈ PD.Fil a, algebraMap E BdR c * b ∈ PD.Fil a)
    (htr : ∀ σ : LL →ₐ[Qp] E, (∀ k, σ (τ k) = algebraMap K E k) →
      ∃ g, ∀ c, PD.actdR g (ι c) = algebraMap E BdR (σ c))
    (y : T.V ⊗[Qp] BdR) (hy : y ∈ DdRE PD T.ρ τ)
    (h : y ∈ compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) a) : y ∈ FilV PD (LL := LL) (V := T.V) a := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_proj hE
    ((muHom Qp T.V BdR).comp (IsScalarTower.toAlgHom Qp E BdR))
    (Algebra.lsmul Qp Qp (T.V ⊗[Qp] BdR) : LL →ₐ[Qp] _) (fun a c => by
      refine LinearMap.ext fun x => ?_
      simp [muHom_apply LL])
  simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, muHom_apply LL, Algebra.lsmul_apply] at h2 h3 h4 h5
  obtain ⟨hy1, hy2⟩ := (mem_DdRE PD T τ y).1 hy
  rw [← h1 y]
  refine Submodule.sum_mem _ fun σ _ => ?_
  by_cases hσ : ∀ k, σ (τ k) = algebraMap K E k
  · obtain ⟨g, hg⟩ := htr σ hσ
    obtain ⟨u, hu, w, hw, e1⟩ := Submodule.mem_sup.1 h
    have hu' := act_compKer PD T g ι ((IsScalarTower.toAlgHom Qp E BdR).comp σ) hg u hu
    have hk : ∀ x ∈ compKer T ((IsScalarTower.toAlgHom Qp E BdR).comp σ), e σ x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, y, rfl⟩ := hx
        rw [map_sub, h3, h2]
        exact sub_eq_zero.2 (h4 σ (σ c) y).symm
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [h3, hx, smul_zero]
    rw [← (mem_DdR PD T y).1 hy1 g, ← e1, map_add, map_add, hk _ hu', zero_add]
    exact h5 (FilV PD (LL := LL) (V := T.V) a).toAddSubgroup
      (fun c x hx => mu_FilV PD T a _ (hFil c) x hx) (fun c x hx => Submodule.smul_mem _ c hx) σ _
      (act_FilV PD T g a w hw)
  · push Not at hσ
    obtain ⟨k, hk⟩ := hσ
    have h6 : mu Qp LL T.V (algebraMap E BdR (σ (τ k) - algebraMap K E k)) (e σ y) = 0 := by
      rw [map_sub, mu_sub, ← h2, ← h4, ← IsScalarTower.algebraMap_apply, hy2, h3, sub_self]
    have h7 : e σ y = 0 := by
      rw [← mu_one (LL := LL) (e σ y), ← map_one (algebraMap E BdR), ← inv_mul_cancel₀ (sub_ne_zero.2 hk),
        map_mul, ← mu_mu, h6, map_zero]
    rw [h7]
    exact Submodule.zero_mem _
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.deRhamComponent_wachLetter_basis_filtration : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) = W.emb i → (∀ (r : ℕ) (d : Fin r → T.V ⊗[ℚ_[l]] (D.loc l).R.B) (b : Fin r → (D.loc l).R.BdR), (∀ a, d a ∈ Di (HW l) h T i) → LinearIndependent ↥LL.1 d → ∑ a, mulVR T (b a) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0) ∧ (∀ d ∈ Di (HW l) h T i, ∀ a : ℤ, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt ((D.loc l).PD K) T τ a ↔ ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) a) ∧ (∀ w ∈ DdRE ((D.loc l).PD K) T.ρ τ, ∃ d ∈ Di (HW l) h T i, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d - w ∈ ⨆ (τ' : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (_ : τ' ≠ τ), DdRE ((D.loc l).PD K) T.ρ τ') ∧ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) = Module.finrank ↥LL.1 T.V := by
  first | exact @GlobalTheory.NL.CompD.component | exact GlobalTheory.NL.CompD.component | (intros; apply GlobalTheory.NL.CompD.component <;> assumption)
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.NL.LevInj
section Series
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
theorem core {H A N : Type} [AddCommGroup H] [Module (PowerSeries L) H] [CommRing A] [AddCommGroup N]
    [Module A N] (c : H →+ (ℤ → M)) (hinj : Function.Injective c)
    (hc : ∀ (e : PowerSeries L) (y : H), c (e • y) = conv e (c y))
    (lev : A →+* PowerSeries L) (ex : N →+ (ℤ → M)) (Ex : N → H) (hEx : ∀ x, c (Ex x) = ex x)
    (hsm : ∀ a x, ex (a • x) = conv (lev a) (ex x))
    (D : Submodule L M) (hF : Full D (latSpan ex)) (r : ℕ) (hr : r ≤ Module.finrank L D)
    (nb : Module.Basis (Fin r) A N) :
    (∀ e : Fin r → PowerSeries L, ∑ j, conv (e j) (ex (nb j)) = 0 → e = 0) ∧
    (∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L, f = ∑ j, conv (e j) (ex (nb j))) ∧
    ∀ (y : N) (k : ℕ), (∃ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∀ j : ℤ, ex y j = f (j - k)) ↔
      ∀ j, nb.repr y j ∈ (Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}).comap lev := by
  set u : Fin r → H := fun j => Ex (nb j) with hu
  have hsum : ∀ e : Fin r → PowerSeries L, c (∑ j, e j • u j) = ∑ j, conv (e j) (ex (nb j)) := by
    intro e
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hc, hEx]
  have hy : ∀ y, Ex y = ∑ j, lev (nb.repr y j) • u j := by
    intro y
    apply hinj
    rw [hsum, hEx]
    conv_lhs => rw [← nb.sum_repr y, map_sum]
    exact Finset.sum_congr rfl fun j _ => hsm _ _
  have h2 : ∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L,
      f = c (∑ j, e j • u j) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨e, x, rfl⟩ := hf
      refine ⟨fun j => e * lev (nb.repr x j), ?_⟩
      rw [← hEx, ← hc, hy, Finset.smul_sum]
      simp only [mul_smul]
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨e, rfl⟩ := hf
      obtain ⟨e', rfl⟩ := hg
      exact ⟨e + e', by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]⟩
    | smul s f _ hf =>
      obtain ⟨e, rfl⟩ := hf
      refine ⟨fun j => PowerSeries.C s * e j, ?_⟩
      rw [← conv_C, ← hc, Finset.smul_sum]
      simp only [mul_smul]
  have hli : LinearIndependent (PowerSeries L) u := by
    obtain ⟨d, hd⟩ := exists_linearIndependent_of_le_finrank hr
    have hd' : LinearIndependent L (fun a => (d a : M)) := hd.map' D.subtype (Submodule.ker_subtype _)
    obtain ⟨m, hm⟩ := hF
    have hw : ∀ a, (Pi.single (m : ℤ) (d a : M) : ℤ → M) ∈ (latSpan ex : Submodule L (ℤ → M)) := by
      intro a
      refine hm _ (fun k => ?_) (fun k hk => Pi.single_eq_of_ne hk.ne _)
      by_cases hk : k = m
      · subst hk
        simp
      · rw [Pi.single_eq_of_ne hk]
        exact D.zero_mem
    choose E hE using fun a => h2 _ (hw a)
    refine indep_of_span u (fun a => ∑ j, E a j • u j) ?_ fun a =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    ext n
    have h1 := congrFun (congrArg c hg) ((m : ℤ) + n)
    rw [map_sum, map_zero, Finset.sum_apply] at h1
    simp only [hc, ← hE, conv_single, Pi.zero_apply] at h1
    simpa using Fintype.linearIndependent_iff.1 hd' _ h1 a
  refine ⟨fun e he => ?_, fun f hf => ?_, fun y k => ⟨?_, fun h => ?_⟩⟩
  · rw [← hsum] at he
    funext j
    exact Fintype.linearIndependent_iff.1 hli e (hinj (he.trans (map_zero c).symm)) j
  · obtain ⟨e, rfl⟩ := h2 f hf
    exact ⟨e, hsum e⟩
  · rintro ⟨f, hf, hk⟩ j
    obtain ⟨e, rfl⟩ := h2 f hf
    have h3 : Ex y = (PowerSeries.X : PowerSeries L) ^ k • ∑ j, e j • u j := by
      apply hinj
      funext j
      rw [hc, conv_X_pow, hEx, hk]
    rw [hy, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
    simp only [← mul_smul, ← sub_smul] at h3
    have h4 := Fintype.linearIndependent_iff.1 hli _ h3 j
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact ⟨e j, sub_eq_zero.1 h4⟩
  · simp only [Ideal.mem_comap, Ideal.mem_span_singleton] at h
    choose e he using h
    refine ⟨c (∑ j, e j • u j), ?_, fun j => ?_⟩
    · rw [hsum]
      exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨e j, nb j, rfl⟩
    · refine Eq.trans ?_ (conv_X_pow (L := L) k _ j)
      rw [← hc, ← hEx, hy, Finset.smul_sum]
      simp only [he, mul_smul]
end Series
end GlobalTheory.NL.LevInj
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.NL.LevInj
section Series
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
theorem core' {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (lev : A →+* PowerSeries L) (ex : N →+ (ℤ → M)) (hb : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0)
    (hsm : ∀ a x, ex (a • x) = conv (lev a) (ex x))
    (D : Submodule L M) (hF : Full D (latSpan ex)) (r : ℕ) (hr : r ≤ Module.finrank L D)
    (nb : Module.Basis (Fin r) A N) :
    (∀ e : Fin r → PowerSeries L, ∑ j, conv (e j) (ex (nb j)) = 0 → e = 0) ∧
    (∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L, f = ∑ j, conv (e j) (ex (nb j))) ∧
    ∀ (y : N) (k : ℕ), (∃ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∀ j : ℤ, ex y j = f (j - k)) ↔
      ∀ j, nb.repr y j ∈ (Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}).comap lev := by
  letI : Module (PowerSeries L) (HahnModule ℤ L M) := Module.compHom _ (HahnSeries.ofPowerSeries ℤ L)
  let c : HahnModule ℤ L M →+ (ℤ → M) :=
    AddMonoidHom.mk' (fun y => ((HahnModule.of L).symm y).coeff) (fun _ _ => rfl)
  have hbd : ∀ x, BddBelow (Function.support (ex x)) := fun x => by
    obtain ⟨m, hm⟩ := hb x
    exact ⟨m, fun k hk => not_lt.1 fun h => hk (hm k h)⟩
  exact core c (fun a b h => (HahnModule.of L).symm.injective (HahnSeries.ext h))
    (fun e y => coeff_smul_hahn e y) lev ex
    (fun x => HahnModule.of L (HahnSeries.ofSuppBddBelow (ex x) (hbd x))) (fun _ => rfl) hsm D hF r hr nb
end Series
end GlobalTheory.NL.LevInj
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.NL.LevInj
theorem expansion_basis : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) → Full (Di (HW l) h T i) (Lat C h T i ζ) → (∀ (a : AA K LL) (x : ↥(W.N T)), ex C h T i ζ (a • x) = conv (W.lev i ζ a) (ex C h T i ζ x)) ∧ ∀ (r : ℕ) (nb : Module.Basis (Fin r) (AA K LL) ↥(W.N T)), (∀ e : Fin r → PowerSeries ↥LL.1, ∑ j, conv (e j) (ex C h T i ζ (nb j)) = 0 → e = 0) ∧ (∀ f ∈ Lat C h T i ζ, ∃ e : Fin r → PowerSeries ↥LL.1, f = ∑ j, conv (e j) (ex C h T i ζ (nb j))) ∧ ∀ (y : ↥(W.N T)) (k : ℕ), (∃ f ∈ Lat C h T i ζ, ∀ j : ℤ, ex C h T i ζ y j = f (j - k)) ↔ ∀ j, nb.repr y j ∈ van W i ζ k := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ _ hF
  have hsm : ∀ (a : AA K LL) (x : ↥(W.N T)), ex C h T i ζ (a • x) = conv (W.lev i ζ a) (ex C h T i ζ x) :=
    lift_smul W T i ζ _ ((C.C K s LL h).tie.levN_eq T i ζ)
  refine ⟨hsm, fun r nb => ?_⟩
  haveI := LL.2
  haveI : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  have hr : r ≤ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) := by
    rw [card_eq_rank W T hT r nb,
      (GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ (D.locT l) K LL T.V T.ρ).1 (card_emb W) hT]
    exact rank_le T
  exact core' (levRing W i ζ) ((C.C K s LL h).tie.levB T i ζ) ((C.C K s LL h).tie.levB_supp T i ζ)
    hsm _ hF r hr nb
end GlobalTheory.NL.LevInj
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wachExpansion_basis_divisibility : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) → Full (Di (HW l) h T i) (Lat C h T i ζ) → (∀ (a : AA K LL) (x : ↥(W.N T)), ex C h T i ζ (a • x) = conv (W.lev i ζ a) (ex C h T i ζ x)) ∧ ∀ (r : ℕ) (nb : Module.Basis (Fin r) (AA K LL) ↥(W.N T)), (∀ e : Fin r → PowerSeries ↥LL.1, ∑ j, conv (e j) (ex C h T i ζ (nb j)) = 0 → e = 0) ∧ (∀ f ∈ Lat C h T i ζ, ∃ e : Fin r → PowerSeries ↥LL.1, f = ∑ j, conv (e j) (ex C h T i ζ (nb j))) ∧ ∀ (y : ↥(W.N T)) (k : ℕ), (∃ f ∈ Lat C h T i ζ, ∀ j : ℤ, ex C h T i ζ y j = f (j - k)) ↔ ∀ j, nb.repr y j ∈ van W i ζ k := by
  first | exact @GlobalTheory.NL.LevInj.expansion_basis | exact GlobalTheory.NL.LevInj.expansion_basis | (intros; apply GlobalTheory.NL.LevInj.expansion_basis <;> assumption)
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.NL.PerS
set_option synthInstance.maxHeartbeats 200000
theorem image : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → ∃ Ψ : ↥(W.N T) → T.V ⊗[ℚ_[l]] (D.loc l).R.BdR, (∀ x, Ψ x ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0) ∧ (∀ z ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → (D.loc l).R.BdR) (x : Fin m → ↥(W.N T)), (∀ j, b j ∈ ((D.loc l).PD K).Fil 0) ∧ z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι) ∧ ∀ (x : ↥(W.N T)) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex C h T i ζ x r = 0) → ∃ c : ℤ, ∀ M : ℕ, mulVR T (tS (D.loc l) s ^ a) (Ψ x) - ∑ r ∈ Finset.range M, mulVR T (tS (D.loc l) s ^ r) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex C h T i ζ x ((r : ℤ) - (a : ℤ)))) ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) ((M : ℤ) - c) := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ τ ι hcomp
  obtain ⟨m, hS1, hS2⟩ := GlobalTheory.NL.SandArb.sandwich D HW F l K s LL h T hT
  obtain ⟨hX, -, hinj, -⟩ := GlobalTheory.NL.IoXQ.main D HW F l K s LL h
  have hι0 : ∀ c, ι c ∈ ((D.loc l).PD (Formalism.MainNotions.LocalSituation.botExt l)).Fil 0 := fun c =>
    GlobalTheory.ExpImage.EmbFil.emb_mem_fil_zero l (D.loc l) (D.locA l) (D.locT l) LL ι c
  have hι : ∀ c, ι c ∈ ((D.loc l).PD K).Fil 0 := fun c =>
    (Set.ext_iff.1 ((D.loc l).PD_Fil (Formalism.MainNotions.LocalSituation.botExt l) K 0) (ι c)).1 (hι0 c)
  exact core (Cm l) h T hT i ζ τ ι hcomp hι m hinj _ (congrArg (fun z => inclR LL z ^ m) hX) hS1 hS2
end GlobalTheory.NL.PerS
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wach_image_deRham_plus_component_level : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → ∃ Ψ : ↥(W.N T) → T.V ⊗[ℚ_[l]] (D.loc l).R.BdR, (∀ x, Ψ x ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0) ∧ (∀ z ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → (D.loc l).R.BdR) (x : Fin m → ↥(W.N T)), (∀ j, b j ∈ ((D.loc l).PD K).Fil 0) ∧ z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι) ∧ ∀ (x : ↥(W.N T)) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex C h T i ζ x r = 0) → ∃ c : ℤ, ∀ M : ℕ, mulVR T (tS (D.loc l) s ^ a) (Ψ x) - ∑ r ∈ Finset.range M, mulVR T (tS (D.loc l) s ^ r) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex C h T i ζ x ((r : ℤ) - (a : ℤ)))) ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) ((M : ℤ) - c) := by
  first | exact @GlobalTheory.NL.PerS.image | exact GlobalTheory.NL.PerS.image | (intros; apply GlobalTheory.NL.PerS.image <;> assumption)
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
namespace GlobalTheory.NL.FullLevel
set_option maxHeartbeats 1600000
theorem full_lat : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → Full (Di (HW l) h T i) (Lat C h T i ζ) := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ hζ
  obtain ⟨h1, h2, -, -, hc⟩ := Points.points D HW l K s LL h
  obtain ⟨τ, hτ⟩ := h1 i ζ hζ
  obtain ⟨-, -, ι, hι⟩ := h2 i ζ τ hτ
  obtain ⟨Ψ, -, hspan, hΨ⟩ := GlobalTheory.T.wach_image_deRham_plus_component_level D HW F Cm l K s LL h T hT i ζ τ ι hι
  obtain ⟨ev, hev, -, ht, -⟩ := EvdR.exists_ev_dR D l K LL s ι
  have := GlobalTheory.Per.LetterDim.finite_Dcris ((D.loc l).PD K) T.ρ hT
  have : Module.Finite ↥LL.1 ↥(Di (HW l) h T i) :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : Di (HW l) h T i ≤ Dcris _ T.ρ))
      (Submodule.inclusion_injective _)
  refine full_of_span ((D.loc l).PD K) T ι (Di (HW l) h T i)
    ((GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ (D.locT l) K LL T.V T.ρ).1 hc hT _)
    (ex C h T i ζ) (fun x k => (C.C K s LL h).tie.levB_mem T i ζ x k)
    (fun x => (C.C K s LL h).tie.levB_supp T i ζ x) (tS (D.loc l) s) ht ev hev Ψ (fun z hz => ?_) hΨ
  obtain ⟨m, b, x, -, hx⟩ := hspan z hz
  exact ⟨m, b, x, hx⟩
end GlobalTheory.NL.FullLevel
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wach_expansions_span_full_lattice : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → Full (Di (HW l) h T i) (Lat C h T i ζ) := by
  first | exact @GlobalTheory.NL.FullLevel.full_lat | exact GlobalTheory.NL.FullLevel.full_lat | (intros; apply GlobalTheory.NL.FullLevel.full_lat <;> assumption)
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.WachModulePoleQuotient
set_option maxHeartbeats 1000000
theorem mem_N_iff_expansion : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (k : ℕ) (x : W.DD T) (hx : W.Q ^ k • x ∈ W.N T), x ∈ W.N T ↔ ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → ∃ f ∈ Lat C h T i ζ, ∀ j : ℤ, ex C h T i ζ ⟨W.Q ^ k • x, hx⟩ j = f (j - k) := by
  intro D HW F Cm l _ K s LL h W C T hT k x hx
  obtain ⟨nb⟩ := GlobalTheory.NL.N_basis D HW F l K s LL h T hT
  refine mem_N_iff_of_points W T nb (fun i ζ => IsPrimitiveRoot ζ (l ^ s)) _ k x hx ?_ ?_ ?_ ?_
  · intro i ζ hζ
    exact ((GlobalTheory.NL.LevInj.expansion_basis D HW F Cm l K s LL h T hT i ζ ⟨s, hζ⟩
      (GlobalTheory.NL.FullLevel.full_lat D HW F Cm l K s LL h T hT i ζ hζ)).2 _ nb).2.2 _ k
  · intro i ζ hζ
    obtain ⟨⟨w, _, hw⟩, -⟩ := (GlobalTheory.NL.lev_at_root_of_unity D HW l K s LL h i ζ ⟨s, hζ⟩).2.2.2.1 hζ
    exact ⟨w, hw⟩
  · exact (GlobalTheory.NL.WDiv.weierstrass_dense D HW l K s LL h).1 k
  · have h0 := ((GlobalTheory.NL.IoXQ.main D HW F l K s LL h).2.2.2.2.2.2 0).2
    simpa using h0
end GlobalTheory.NL.WachModulePoleQuotient
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_wachN_iff_expansion : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (k : ℕ) (x : W.DD T) (hx : W.Q ^ k • x ∈ W.N T), x ∈ W.N T ↔ ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → ∃ f ∈ Lat C h T i ζ, ∀ j : ℤ, ex C h T i ζ ⟨W.Q ^ k • x, hx⟩ j = f (j - k) := by
  first | exact @GlobalTheory.NL.WachModulePoleQuotient.mem_N_iff_expansion | exact GlobalTheory.NL.WachModulePoleQuotient.mem_N_iff_expansion | (intros; apply GlobalTheory.NL.WachModulePoleQuotient.mem_N_iff_expansion <;> assumption)
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.GamQ
set_option maxHeartbeats 4000000
theorem gam_Q_pow : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let C := Cm l; let u : ↥LL.1 := algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL)); ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ k : ℕ, (∀ x : W.DD T, W.Q ^ k • x ∈ W.N T → W.Q ^ k • W.γ T x ∈ W.N T) ∧ ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → ∃ w : PowerSeries ↥LL.1, PowerSeries.constantCoeff w = u ^ (-(k : ℤ)) ∧ ∀ (x : W.DD T) (hx : W.Q ^ k • x ∈ W.N T) (hγ : W.Q ^ k • W.γ T x ∈ W.N T) (j : ℤ), ex C h T i ζ ⟨W.Q ^ k • W.γ T x, hγ⟩ j = conv w (fun m => u ^ m • ex C h T i ζ ⟨W.Q ^ k • x, hx⟩ m) j := by
  intro D HW F Cm l _ K s LL h W C u T hT k
  obtain ⟨χ, -, -, hγ₀, -, hQ, -, -⟩ := GlobalTheory.NL.CycRing.rings_cyclotomic D HW l K s LL h
  obtain ⟨b, hb⟩ := ((GlobalTheory.Cyc.XX_QQ_properties l ↥(OL LL) s h.1).2.2.2.2.2.1 (χ W.gam)).2
  let U : AA K LL := fun _ => 1 + GlobalTheory.Cyc.XX l ↥(OL LL) s * b
  have hγQ : W.γA W.gam W.Q = W.Q * U := by
    funext i
    show W.γ₀ W.gam (W.Q i) = W.Q i * U i
    rw [hγ₀, hQ]
    exact hb
  have hUu : IsUnit U := Pi.isUnit_iff.2 fun _ => isUnit_one_add _ (by simp [GlobalTheory.Cyc.XX])
  have hγs : ∀ (a : AA K LL) (y : W.DD T), W.γ T (a • y) = W.γA W.gam a • W.γ T y := by
    intro a y
    have := W.γD_smul T W.gam (algebraMap (AA K LL) W.EE a) y
    rw [algebraMap_smul, W.γE_ext, algebraMap_smul] at this
    exact this
  let v : AA K LL := ((hUu.unit ^ k)⁻¹ : (AA K LL)ˣ)
  have hvU : v * U ^ k = 1 := by
    show (((hUu.unit ^ k)⁻¹ : (AA K LL)ˣ) : AA K LL) * U ^ k = 1
    have e : U ^ k = ((hUu.unit ^ k : (AA K LL)ˣ) : AA K LL) := by
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    rw [e, Units.inv_mul]
  have key : ∀ y : W.DD T, W.Q ^ k • W.γ T y = v • W.γ T (W.Q ^ k • y) := by
    intro y
    rw [hγs, map_pow, hγQ, mul_pow, smul_smul, mul_left_comm, hvU, mul_one]
  refine ⟨fun x hx => ?_, fun i ζ hζ => ?_⟩
  · rw [key]
    exact (W.N T).smul_mem v (W.N_Γ T W.gam _ hx)
  have hfull := GlobalTheory.NL.FullLevel.full_lat D HW F Cm l K s LL h T hT i ζ hζ
  have hlev := (GlobalTheory.NL.LevInj.expansion_basis D HW F Cm l K s LL h T hT i ζ ⟨s, hζ⟩ hfull).1
  refine ⟨W.lev i ζ v, ?_, fun x hx hγ j => ?_⟩
  · have hg := W.gam_gen
    rw [(HW l).W_s] at hg
    have hΓ := ((Cm l).C K s LL h).tie.lev_Γ W.gam i ζ ζ s 1
      (by rw [(D.loc l).PD_p]; exact hζ) (by rw [Nat.cast_one]; exact hg.ge) (pow_one ζ).symm W.Q
    have hΓ' : W.lev i ζ W.Q * W.lev i ζ U = PowerSeries.rescale u (W.lev i ζ W.Q) := by
      rw [← map_mul, ← hγQ]; exact hΓ
    obtain ⟨w0, hw0, hQw⟩ := ((GlobalTheory.NL.lev_at_root_of_unity D HW l K s LL h i ζ ⟨s, hζ⟩).2.2.2.1 hζ).1
    rw [hQw, map_mul, PowerSeries.rescale_X] at hΓ'
    have h1 : w0 * W.lev i ζ U = PowerSeries.C u * PowerSeries.rescale u w0 := by
      apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ↥LL.1))
      linear_combination hΓ'
    have h2 := congrArg (PowerSeries.coeff 0) h1
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul] at h2
    have hw0c : PowerSeries.constantCoeff w0 ≠ 0 := (hw0.map PowerSeries.constantCoeff).ne_zero
    have hUc : PowerSeries.constantCoeff (W.lev i ζ U) = u := by
      apply mul_left_cancel₀ hw0c
      rw [h2, mul_comm]
    have h3 := congrArg PowerSeries.constantCoeff (congrArg (W.lev i ζ) hvU)
    rw [map_mul, map_pow, map_one, map_mul, map_pow, map_one, hUc] at h3
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left h3
  · have e1 : (⟨W.Q ^ k • W.γ T x, hγ⟩ : ↥(W.N T)) =
        v • (⟨W.γD T W.gam (W.Q ^ k • x), W.N_Γ T W.gam _ hx⟩ : ↥(W.N T)) :=
      Subtype.ext (key x)
    have e2 : ex C h T i ζ ⟨W.γD T W.gam (W.Q ^ k • x), W.N_Γ T W.gam _ hx⟩ =
        fun m => u ^ m • ex C h T i ζ ⟨W.Q ^ k • x, hx⟩ m :=
      funext fun m => GlobalTheory.NL.GradedLat.ex_gam C h T hT i ζ hζ.pow_eq_one ⟨W.Q ^ k • x, hx⟩ m
    rw [e1, hlev, e2]
end GlobalTheory.NL.GamQ
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wachN_invQPow_gamma_stable : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let C := Cm l; let u : ↥LL.1 := algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL)); ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ k : ℕ, (∀ x : W.DD T, W.Q ^ k • x ∈ W.N T → W.Q ^ k • W.γ T x ∈ W.N T) ∧ ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → ∃ w : PowerSeries ↥LL.1, PowerSeries.constantCoeff w = u ^ (-(k : ℤ)) ∧ ∀ (x : W.DD T) (hx : W.Q ^ k • x ∈ W.N T) (hγ : W.Q ^ k • W.γ T x ∈ W.N T) (j : ℤ), ex C h T i ζ ⟨W.Q ^ k • W.γ T x, hγ⟩ j = conv w (fun m => u ^ m • ex C h T i ζ ⟨W.Q ^ k • x, hx⟩ m) j := by
  first | exact @GlobalTheory.NL.GamQ.gam_Q_pow | exact GlobalTheory.NL.GamQ.gam_Q_pow | (intros; apply GlobalTheory.NL.GamQ.gam_Q_pow <;> assumption)
end
section
namespace GlobalTheory.NL.KillLevels
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option synthInstance.maxHeartbeats 400000
theorem annihilate : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ y : ℕ, 1 ≤ y → ∀ Fs : Finset (↥(OL LL))ˣ, (∀ a ∈ Jumps (PD := (D.loc l).PD K) T, ∀ j : ℕ, 1 ≤ j → j ≤ y → uU W ^ (-(a + j)) ∈ Fs) → ∀ x ∈ invN W T (W.Q ^ y), Polynomial.aeval (W.γ T) (∏ c ∈ Fs, ((Polynomial.X : Polynomial ↥(OL LL)) - Polynomial.C (Units.val c))) x ∈ W.N T := by
  classical
  intro D HW F Cm l _ K s LL h W T hT y hy Fs hFs x hx
  have hx' : W.Q ^ y • x ∈ W.N T := by simpa [invN, smulA] using hx
  obtain ⟨hγ, hgam⟩ := GlobalTheory.T.wachN_invQPow_gamma_stable D HW F Cm l K s LL h T hT y
  let S : W.DD T → Prop := fun z => W.Q ^ y • z ∈ W.N T
  let op : (↥(OL LL))ˣ → W.DD T → W.DD T := fun d z => W.γ T z - (d : ↥(OL LL)) • z
  let Pf : Finset (↥(OL LL))ˣ → W.DD T → W.DD T := fun A z =>
    Polynomial.aeval (W.γ T) (∏ c ∈ A, ((Polynomial.X : Polynomial ↥(OL LL)) - Polynomial.C (Units.val c))) z
  have hP0 : ∀ z, Pf ∅ z = z := by intro z; simp [Pf]
  have hP : ∀ A d z, d ∈ A → Pf A z = Pf (A.erase d) (op d z) := fun A d z hd => aeval_erase W T A d z hd
  have hS : ∀ d z, S z → S (op d z) := fun d z hz =>
    (map_sub_smul W T 0 1 (((Cm l).C K s LL h).tie.levB T 0 1)
      (GlobalTheory.NL.Model.ex_smul (Cm l) h T 0 1) y z (d : ↥(OL LL)) hz (hγ z hz)).1
  have hSA : ∀ A z, S z → S (Pf A z) := by
    intro A
    refine Finset.induction_on A ?_ ?_
    · intro z hz; rw [hP0]; exact hz
    · intro d A hd ih z hz
      rw [hP (insert d A) d z (Finset.mem_insert_self d A), Finset.erase_insert hd]
      exact ih _ (hS d z hz)
  have hQ : S (Pf Fs x) := hSA Fs x hx'
  refine (GlobalTheory.T.mem_wachN_iff_expansion D HW F Cm l K s LL h T hT y (Pf Fs x) hQ).2 ?_
  intro i ζ hζ
  obtain ⟨τ, hτ⟩ := (GlobalTheory.NL.Points.points D HW l K s LL h).1 i ζ hζ
  obtain ⟨w, hw0, hw⟩ := hgam i ζ hζ
  have hlat := GlobalTheory.NL.LatFil.lat_eq_fil D HW F Cm l K s LL h T hT i ζ τ hτ
  let c : ℤ → (↥(OL LL))ˣ := fun k => uU W ^ (k - (y : ℤ))
  have hu0 : algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL)) ≠ 0 :=
    ((W.χΓ W.gam).isUnit.map (algebraMap ↥(OL LL) ↥LL.1)).ne_zero
  have hc : Function.Injective c := by
    intro a b hab
    by_contra hne
    have h1 : algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL)) ^ (a - (y : ℤ)) =
        algebraMap ↥(OL LL) ↥LL.1 (W.χΓ W.gam : ↥(OL LL)) ^ (b - (y : ℤ)) :=
      (algebraMap_uU_zpow W _).symm.trans
        ((congrArg (fun e : (↥(OL LL))ˣ => algebraMap ↥(OL LL) ↥LL.1 (e : ↥(OL LL))) hab).trans
          (algebraMap_uU_zpow W _))
    refine GlobalTheory.NL.AtZero.chi_gam_zpow_ne_one W (a - b) (sub_ne_zero.2 hne) ?_
    have e : a - b = (a - (y : ℤ)) - (b - (y : ℤ)) := by ring
    rw [e, zpow_sub₀ hu0, h1, div_self (zpow_ne_zero _ hu0)]
  have hE : ∀ z, S z → ∀ j, Ex (Cm l) h T i ζ y z j ∈ SubF (HW l) h T i τ j := by
    intro z hz j
    rw [Ex_eq (Cm l) h T i ζ y z hz]
    exact ((hlat _).1 (GlobalTheory.NL.Model.ex_mem_Lat (Cm l) h T i ζ ⟨_, hz⟩)).2 j
  have hbdd : ∀ z, S z → ∃ m : ℤ, ∀ k < m, Ex (Cm l) h T i ζ y z k = 0 := by
    intro z hz
    rw [Ex_eq (Cm l) h T i ζ y z hz]
    exact ((Cm l).C K s LL h).tie.levB_supp T i ζ ⟨_, hz⟩
  obtain ⟨m, hm⟩ := hbdd x hx'
  have key := kill (SubF (HW l) h T i τ) y S (Ex (Cm l) h T i ζ y) c hc Pf op hP0 hP hS hE
    (fun d z k hz hk =>
      ⟨(step (Cm l) h T i ζ τ y w hw0 hγ hw hE (d : ↥(OL LL)) z k hz hk).1, fun hd =>
        (step (Cm l) h T i ζ τ y w hw0 hγ hw hE (d : ↥(OL LL)) z k hz hk).2
          (by rw [hd]; exact algebraMap_uU_zpow W _)⟩)
    Fs x m hx' (fun j hj => by rw [hm j hj]; exact Submodule.zero_mem _)
    (fun k _ hb => by
      obtain ⟨a, ha, h1, h2⟩ := exists_jump (HW l) h T i τ y k hb
      have h3 := hFs a ⟨τ, ha⟩ ((y : ℤ) - k - a).toNat (by omega) (by omega)
      have e : -(a + ((((y : ℤ) - k - a).toNat : ℕ) : ℤ)) = k - (y : ℤ) := by omega
      rw [e] at h3
      exact h3)
  obtain ⟨m', hm'⟩ := hbdd _ hQ
  refine ⟨fun j => Ex (Cm l) h T i ζ y (Pf Fs x) (j + y), (hlat _).2 ⟨⟨m' - y, fun k hk => hm' _ (by omega)⟩,
    fun k => ?_⟩, fun j => ?_⟩
  · have h1 := key (k + y)
    rw [add_sub_cancel_right] at h1
    exact h1
  · show _ = Ex (Cm l) h T i ζ y (Pf Fs x) (j - y + y)
    rw [sub_add_cancel, Ex_eq (Cm l) h T i ζ y _ hQ]
end GlobalTheory.NL.KillLevels
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ y : ℕ, 1 ≤ y → ∀ Fs : Finset (↥(OL LL))ˣ, (∀ a ∈ Jumps (PD := (D.loc l).PD K) T, ∀ j : ℕ, 1 ≤ j → j ≤ y → uU W ^ (-(a + j)) ∈ Fs) → ∀ x ∈ invN W T (W.Q ^ y), Polynomial.aeval (W.γ T) (∏ c ∈ Fs, ((Polynomial.X : Polynomial ↥(OL LL)) - Polynomial.C (Units.val c))) x ∈ W.N T := by
  first | exact @GlobalTheory.NL.KillLevels.annihilate | exact GlobalTheory.NL.KillLevels.annihilate | (intros; apply GlobalTheory.NL.KillLevels.annihilate <;> assumption)
