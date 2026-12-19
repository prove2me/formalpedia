-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_cuspForm_of_isZKFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:19:43.661157+00:00
-- url     : https://prove2.me/submissions/99445856-7d43-48e2-8bf6-7257c6d2b329

import Mathlib
import Definitions.hex_13.hex_a6.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContinuous
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Theorems.hex_30.hex_46.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_mul_coe
import Theorems.hex_ef.hex_e4.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_coe_mul
import Theorems.hex_ac.hex_23.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_mul_infEmb
import Theorems.hex_62.hex_3d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_liftOne_coe
import Theorems.hex_13.hex_43.Thm_GroundTheory_Automorphic_CuspidalSpectrum_liftOne_centralSection_mul
import Theorems.hex_80.hex_e1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_isContRep_of_mem_span
import Theorems.hex_f2.hex_23.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finiteDimensional_span_liftOne
import Theorems.hex_25.hex_24.Thm_GroundTheory_Automorphic_CuspidalSpectrum_eq_integral_of_integrated_eq
import Theorems.hex_60.hex_bf.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_uAction_slice
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_d5.hex_e2.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_fa.hex_34.Thm_GroundTheory_Automorphic_AutomorphicForm_measurableSet_unipFundamentalDomain
import Theorems.hex_ff.hex_d2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_ae_eq_quotFun
import Theorems.hex_b2.hex_75.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_of_eq
import Theorems.hex_2e.hex_a9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_translate
import Theorems.hex_ad.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coeFn_cuspToL2
import Theorems.hex_c4.hex_8e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_contRep_of_zkFinite
import Theorems.hex_20.hex_3e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isContRep_integrated_archRepT
import Theorems.hex_12.hex_de.Thm_GroundTheory_Automorphic_CuspidalSpectrum_quotFun_mk
import Theorems.hex_6f.hex_57.Thm_GroundTheory_Automorphic_CuspidalSpectrum_retractOne_mul_finEmb
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
import Definitions.hex_bb.hex_6e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsIsOpenForallCuspRepTFinOneEq

/- Private copy of GroundTheory.Automorphic.CuspidalSpectrum.toLp_cuspRepT with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem _root_.GroundTheory.Automorphic.CuspidalSpectrum.toLp_cuspRepT (g : normOneGL K n) (v : CuspL2 μ) :
    toLp μ (cuspRepT μ g v) = rightRegularRep Γ₁ μ g (toLp μ v) := rfl
end GroundTheory.Automorphic.CuspidalSpectrum
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.quotFun_mk



set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
set_option maxHeartbeats 1000000
namespace GroundTheory.Automorphic.CuspidalSpectrum
private theorem p2mOriginalCandidate (v : CuspL2 μ) (hv : IsZKFinite μ v) :
    ∃ φ : cuspForms K n,
      ((cuspToL2 μ φ : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ)) = toLp μ v ∧
      ∀ (s : {r : ℝ // 0 < r}) (g : AdelicGLn.AdelicGL K n),
        (φ : AdelicGLn.AdelicGL K n → ℂ) (centralSection K n s * g) = (φ : AdelicGLn.AdelicGL K n → ℂ) g := by
  obtain ⟨hs, hK, hZ⟩ := hv
  have hνH : (Measure.haar : Measure (archGroup K n)).IsHaarMeasure := inferInstance
  obtain ⟨κ, U, Φ, C, hκt, hκv, hU, hrep, hb, hΦU, hcusp⟩ :=
    exists_contRep_of_zkFinite μ Measure.haar v hs hK hZ
  have hΦκ := eq_integral_of_integrated_eq μ Measure.haar hrep hb hκt hκv

  have hslice : ∀ g, archSlice (liftOne Φ) g = fun x => Φ (retractOne g * archP K n x) :=
    fun g => funext fun x => by
      rw [archSlice_apply, liftOne, retractOne_mul_infEmb]
  have hsm : IsArchSmooth (liftOne Φ) := fun g => by
    rw [hslice g]
    exact isSmoothFun_slice Measure.haar hrep.1 hκt hΦκ _

  have hfin : ∀ g, ∀ᶠ y in 𝓝 (1 : AdelicGLn.FiniteAdelicGL K n),
      liftOne Φ (g * finEmb K n y) = liftOne Φ g := by
    intro g
    filter_upwards [(finOpenSubgroup U hU).mem_nhds_one] with y hy
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hy
    show Φ (retractOne (g * finEmb K n (u : AdelicGLn.FiniteAdelicGL K n))) = Φ (retractOne g)
    rw [retractOne_mul_finEmb g u.2]
    exact hΦU u hu _

  have hli : IsLeftInvariant (liftOne Φ) := by
    intro γ g
    have hγ1 : AdelicGLn.diagonal K n γ ∈ normOneGL K n := rationalGL_le_normOneGL ⟨γ, rfl⟩
    have hγΓ : (⟨AdelicGLn.diagonal K n γ, hγ1⟩ : normOneGL K n) ∈ Γ₁ := ⟨γ, rfl⟩
    exact (congrArg Φ (retractOne_coe_mul ⟨_, hγ1⟩ g)).trans (hrep.2.1 _ hγΓ _)

  have hKf : IsKFinite (liftOne Φ) := by
    unfold IsKFinite
    obtain ⟨W, hWdef⟩ : ∃ W : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ₁ μ)),
        W = Submodule.span ℂ (Set.range fun k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
          toLp μ (cuspRepT μ ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩ v)) := ⟨_, rfl⟩
    have hWfin : FiniteDimensional ℂ W := by
      have e : W = (Submodule.span ℂ (Set.range fun k :
          (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)) =>
            cuspRepT μ ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩ v)).map
              (toLp μ : CuspL2 μ →ₗ[ℂ] Lp ℂ 2 (quotientMeasure Γ₁ μ)) := by
        rw [hWdef, Submodule.map_span, ← Set.range_comp]
        rfl
      rw [e]
      infer_instance
    have hgen : ∀ k : (Reduction.maxCompact : Subgroup (AdelicGLn.AdelicGL K n)),
        IsContRep μ (toLp μ (cuspRepT μ ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩ v))
          (fun y => Φ (y * ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩)) :=
      fun k => (hrep.translate _).of_eq (toLp_cuspRepT μ _ v).symm
    refine finiteDimensional_span_liftOne μ W ?_ _ ?_
    · intro w hw
      rw [hWdef] at hw
      refine exists_isContRep_of_mem_span μ ?_ hw
      rintro _ ⟨k, rfl⟩
      exact ⟨_, hgen k⟩
    · rintro _ ⟨k, rfl⟩
      refine ⟨_, hWdef ▸ Submodule.subset_span ⟨k, rfl⟩, _, hgen k, ?_⟩
      funext g
      show Φ (retractOne (g * (k : AdelicGLn.AdelicGL K n))) = Φ (retractOne g * _)
      rw [← retractOne_mul_coe g ⟨k, Reduction.maxCompact_le_normOneGL k.2⟩]

  have hder : ∀ u : UEnv K n, ∃ F : normOneGL K n → ℂ,
      IsContRep μ (toLp μ ((isExpLieAlgebra K n).uAction (archRepT μ) u ⟨v, hs⟩ : CuspL2 μ)) F ∧
        (uAction u ⟨liftOne Φ, hsm⟩ : AdelicGLn.AdelicGL K n → ℂ) = liftOne F := by
    intro u
    obtain ⟨γ, hγ, hvec, hfun⟩ := exists_uAction_slice μ Measure.haar hs hrep.1 hκt hκv hΦκ u
    refine ⟨fun y => ∫ a, γ a * Φ (y * archP K n a) ∂Measure.haar,
      (isContRep_integrated_archRepT μ Measure.haar hrep hb hγ.continuous hγ.2).of_eq
        (congrArg (toLp μ) hvec).symm, ?_⟩
    funext g
    rw [coe_uAction]
    have e : sliceL g ⟨liftOne Φ, hsm⟩ =
        ⟨fun x => Φ (retractOne g * archP K n x), isSmoothFun_slice Measure.haar hrep.1 hκt hΦκ _⟩ :=
      Subtype.ext (hslice g)
    show ((isExpLieAlgebra K n).rightUAction u (sliceL g ⟨liftOne Φ, hsm⟩) : archGroup K n → ℂ) 1 = _
    rw [e, hfun (retractOne g)]
    show ∫ a, Φ (retractOne g * archP K n (1 * a)) * γ a ∂Measure.haar =
      ∫ a, γ a * Φ (retractOne g * archP K n a) ∂Measure.haar
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    show Φ (retractOne g * archP K n (1 * a)) * γ a = γ a * Φ (retractOne g * archP K n a)
    rw [one_mul, mul_comm]

  have hZf : IsZFinite (⟨liftOne Φ, hsm⟩ : archSmooth K n) := by
    unfold IsZFinite
    set X := (fun z => uAction z (⟨liftOne Φ, hsm⟩ : archSmooth K n)) ''
      ((isExpLieAlgebra K n).centerU : Set (UEnv K n)) with hX
    obtain ⟨W, hWdef⟩ : ∃ W : Submodule ℂ (Lp ℂ 2 (quotientMeasure Γ₁ μ)),
        W = Submodule.span ℂ ((fun z => toLp μ ((isExpLieAlgebra K n).uAction (archRepT μ) z ⟨v, hs⟩ :
          CuspL2 μ)) '' ((isExpLieAlgebra K n).centerU : Set (UEnv K n))) := ⟨_, rfl⟩
    have hWfin : FiniteDimensional ℂ W := by
      have e : W = (Submodule.span ℂ ((fun z => (isExpLieAlgebra K n).uAction (archRepT μ) z ⟨v, hs⟩) ''
          ((isExpLieAlgebra K n).centerU : Set (UEnv K n)))).map
            ((toLp μ : CuspL2 μ →ₗ[ℂ] Lp ℂ 2 (quotientMeasure Γ₁ μ)).comp
              ((isExpLieAlgebra K n).smoothVectors (archRepT μ)).subtype) := by
        rw [hWdef, Submodule.map_span, Set.image_image]
        rfl
      rw [e]
      infer_instance
    have hT : Function.Injective (archSmooth K n).subtype := Subtype.val_injective
    have hfd : FiniteDimensional ℂ (Submodule.span ℂ ((archSmooth K n).subtype '' X)) := by
      refine finiteDimensional_span_liftOne μ W ?_ _ ?_
      · intro w hw
        rw [hWdef] at hw
        refine exists_isContRep_of_mem_span μ ?_ hw
        rintro _ ⟨z, -, rfl⟩
        obtain ⟨F, hF, -⟩ := hder z
        exact ⟨F, hF⟩
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        obtain ⟨F, hF, hFe⟩ := hder z
        exact ⟨_, hWdef ▸ Submodule.subset_span ⟨z, hz, rfl⟩, F, hF, hFe⟩
    rw [← Submodule.map_span] at hfd
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective (archSmooth K n).subtype hT (Submodule.span ℂ X)).symm

  have hmg : HasModerateGrowth (liftOne Φ) := ⟨C, 0, fun g => by
    rw [pow_zero, mul_one]
    exact hb _⟩

  have hcu : IsCuspidal (liftOne Φ) := by
    intro r hr hrn g
    rw [← hcusp r hr hrn (retractOne g)]
    unfold constantTerm
    refine setIntegral_congr_fun (measurableSet_unipFundamentalDomain (K := K) (n := n) (r := r))
      fun X _ => ?_
    show Φ (retractOne ((unipOne K n r X : AdelicGLn.AdelicGL K n) * g)) = _
    rw [retractOne_coe_mul]
  have haf : IsAutomorphicForm (liftOne Φ) :=
    { isLeftInvariant := hli
      isSmooth := ⟨hsm, hfin⟩
      isKFinite := hKf
      isZFinite := hZf
      hasModerateGrowth := hmg }
  refine ⟨⟨liftOne Φ, haf, hcu⟩, ?_, fun s g => liftOne_centralSection_mul Φ s g⟩
  refine Lp.ext ((coeFn_cuspToL2 μ ⟨liftOne Φ, haf, hcu⟩).trans (EventuallyEq.trans ?_
    hrep.ae_eq_quotFun.symm))
  refine Eventually.of_forall fun q => ?_
  obtain ⟨y, rfl⟩ := mk_surjective Γ₁ q
  rw [cuspQuot_mk, quotFun_mk]
  exact liftOne_coe Φ y

private abbrev p2mClaim.{p2mu_1} : Prop := type_of% (@p2mOriginalCandidate.{p2mu_1})
theorem _root_.solution.{p2mu_1} : p2mClaim.{p2mu_1} := @p2mOriginalCandidate.{p2mu_1}

end GroundTheory.Automorphic.CuspidalSpectrum
