-- Prove2me | solution 1 for GlobalTheory.DiffSpan.iSup_range_diff_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:19:00.159799+00:00
-- url     : https://prove2.me/submissions/ed90653c-3263-40a7-8b66-ba68c954a510

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_ac.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ISupRangeDifferentialEqTopOfJointlyOnto
import Theorems.hex_17.hex_8d.Thm_GlobalTheory_DiffSpan_eq_top_of_countable
import Theorems.hex_73.hex_77.Thm_GlobalTheory_DiffSpan_eq_top_of_span_image
import Theorems.hex_32.hex_cc.Thm_GlobalTheory_DiffSpan_ex_sum
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_DiffSpan_sub_mem_of_ex_eq
import Theorems.hex_eb.hex_ca.Thm_GlobalTheory_DiffSpan_exists_fibre
import Theorems.hex_68.hex_b7.Thm_GlobalTheory_DiffSpan_exists_prod_of_ontoAt
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_19.hex_3f.Thm_GlobalTheory_HomDescent_exists_isMonHom_pull
import Theorems.hex_a8.hex_b5.Thm_GlobalTheory_HomLinear_exists_linear_of_isMonHom
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d8.hex_a1.Thm_GlobalTheory_T_existsUnique_differential_monHom_lieBasis
import Theorems.hex_5e.hex_3a.Thm_GlobalTheory_UnifDifferential_isDiff_of_isLieComb
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.DiffSpan
namespace GlobalTheory.DiffSpan
theorem _root_.solution : ThetaUnifAV → Out.Laws → ∀ (K : Type) [Field K] [NumberField K] (P : Out.PolAV (Sp (𝓞 K))) (F : GenFib P) (σ : K →+* ℂ) (I : Type) (Q : I → Out.PolAV (Sp (𝓞 K))) (FQ : ∀ i, GenFib (Q i)) (f : ∀ i, (Q i).A ⟶ P.A) (M : ∀ i, (Fin (FQ i).P₀.g → K) →ₗ[K] (Fin F.P₀.g → K)), Finite I → (∀ i, IsMonHom (f i)) → (∀ i, (FQ i).IsDiffOf F (f i) (M i)) → OntoAt f (spMap (σ.comp (algebraMap (𝓞 K) K))) → ⨆ i, LinearMap.range (M i) = ⊤ := by
  intro hU hL K _ _ P F σ I Q FQ f M _ hf hM ho
  obtain ⟨P', ψ, v, u, W, hP, tv, ov, hd, he, hW, bW⟩ := exists_fibre hU hL.polBaseChange σ F.P₀ F.basis
  choose Q' χ t r V hQ tt ot _ _ hV bV using fun i => exists_fibre hU hL.polBaseChange σ (FQ i).P₀ (FQ i).basis
  choose f₀ hf₀ e₀ d₀ using fun i => (T.existsUnique_differential_monHom_lieBasis K (Q i) (FQ i) P F (f i) (hf i)).2
  choose f' hf' e' using fun i => HomDescent.exists_isMonHom_pull (hQ i).2.1 hP.2.1 (f₀ i)
  choose Φ hΦ _ dΦ _ using fun i => HomLinear.exists_linear_of_isMonHom (Q' i).A P'.A (Q' i).isAb P'.isAb (Q' i).L P'.L
    _ _ (r i) u hd he (f' i) (hf' i)
  refine eq_top_of_span_image σ _ ?_
  set S := Submodule.span ℂ ((fun m k => σ (m k)) '' ((⨆ i, LinearMap.range (M i) : Submodule K _) : Set (Fin F.P₀.g → K)))
  have hS : ∀ i z, Φ i z ∈ S.map (Fintype.linearCombination ℂ W) := fun i z => by
    obtain ⟨a, rfl⟩ := (bV i).2 z
    rw [Fintype.linearCombination_apply, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨c, hc, -⟩ := (FQ i).basis.2 _ ((FQ i).basis.1 j)
    have h₁ := (lieComb_baseChange K ℂ σ _ _ ψ hP.2.1 _ _ _ _ v (t i j ≫ f' i) ov (d₀ i _ (hM i) c _ hc)).1 (by
      rw [Over.comp_left, Over.comp_left, Category.assoc, e', ← Category.assoc, ot i j, Category.assoc])
    obtain ⟨h₂, h₃⟩ := dΦ i _ _ (tt i j) (hV i j)
    exact ⟨fun k => σ (M i c k), Submodule.subset_span ⟨M i c, Submodule.mem_iSup_of_mem i ⟨c, rfl⟩, rfl⟩,
      (hd _ h₂).unique (UnifDifferential.isDiff_of_isLieComb _ _ _ _ u W v _ _ tv hW h₁) h₃⟩
  have htop : S.map (Fintype.linearCombination ℂ W) = ⊤ := by
    have := u.discrete
    refine eq_top_of_countable _ (Λ := u.Λ) (countable_of_Lindelof_of_discrete (X := u.Λ)) fun z => ?_
    obtain ⟨n, i, x, e⟩ := exists_prod_of_ontoAt (f' := f') (PolFibre.comp F.fib hP).2.1
      (fun i => (PolFibre.comp (FQ i).fib (hQ i)).2.1.1)
      (fun i => by rw [← Category.assoc, e', Category.assoc, e₀, Category.assoc]) ho (u.ex z)
    choose w hw using fun m => (r (i m)).ex_onto (x m)
    refine ⟨∑ m, Φ (i m) (w m), Submodule.sum_mem _ fun m _ => hS _ _, sub_mem_of_ex_eq u ?_⟩
    simp only [ex_sum, hΦ, hw, e]
  exact Submodule.map_injective_of_injective bW.1
    (htop.trans ((Submodule.map_top _).trans (LinearMap.range_eq_top.2 bW.2)).symm)
end GlobalTheory.DiffSpan
