-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartFracSeparable_proof_2a215c07d70f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:30:16.8473+00:00
-- url     : https://prove2.me/submissions/7ed548d7-943b-4970-a6fd-9cbb70e83485

import Mathlib
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartNormSep
import Definitions.hex_50.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartPointSeparable
import Definitions.hex_61.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartFracSeparable
import Theorems.hex_de.hex_48.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_full_a1a443495caf
import Theorems.hex_b4.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_full_170d305c33fb
import Theorems.hex_87.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_full_3c77610d8bea
import Theorems.hex_98.hex_da.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_full_c041cab9ec81
import Theorems.hex_ba.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_full_e01f5bc142f0
import Theorems.hex_49.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_full_6783f27ff1f2
import Theorems.hex_45.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_full_2ed6f60b95ac
import Theorems.hex_3b.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_IsWeightedHomogeneous_map__27b43c6efe6a
import Theorems.hex_50.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_full_fd16d306f769
import Theorems.hex_80.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_full_c65cd628d2cf
import Theorems.hex_bf.hex_87.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_full_a5b1dec7ff9b
import Theorems.hex_9e.hex_51.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_full_95d9082050e7
import Theorems.hex_b6.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_full_63404e90a7dd
import Theorems.hex_09.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartPointTrdeg_full_8a979d6af9b6
import Theorems.hex_c8.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_full_eff1c51b0103
import Theorems.hex_e5.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowFormHomog_full_65ad1b6457fc
import Theorems.hex_fe.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_full_b65f56a48535
import Theorems.hex_c4.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_full_4c3c2858927e
import Theorems.hex_53.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Vertical_DerivSpanTrdeg_full_591c58d6b949
import Theorems.hex_a3.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_full_9b72a19dbb39
import Theorems.hex_ff.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_full_c1ccb373b3b3
import Theorems.hex_16.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_full_53bf62ae21fa
import Theorems.hex_c8.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_full_de3687cec453
import Theorems.hex_b5.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_full_7bc826b94cd6
import Theorems.hex_37.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_full_e2edc04f07c1
import Theorems.hex_90.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_full_aacdd22029c9
import Theorems.hex_47.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_full_af1f18264478
import Theorems.hex_f0.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_full_959c0db1119a
import Theorems.hex_cd.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFormsKer_full_f082507b04ee
import Theorems.hex_1e.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_IncidenceNull_full_c0388e22a0dc
import Theorems.hex_82.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_full_8c462bc5a676
import Theorems.hex_c7.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormDvd_full_799e373b4e84
import Theorems.hex_e2.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormEval_full_81cff2ee7885
import Theorems.hex_b8.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormIrreducible_full_5caaa0159231
import Theorems.hex_72.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormLocalization_full_1e813d5473c2
import Theorems.hex_e7.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormLength_full_787411ed14ea
import Theorems.hex_35.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParAlgIndep_full_2806eb7d8526
import Theorems.hex_f8.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParDVRIsDVR_full_cba5bd2e1390
import Theorems.hex_3e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParFracIsFractionRing_full_98a638335fb7
import Theorems.hex_52.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveScale_full_2b8f4f38918e
import Theorems.hex_f2.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveUnit_full_f1284a905258
import Theorems.hex_b2.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ResidueAlgIndep_full_bf95dcbe41bb
import Theorems.hex_f0.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFieldChange_full_f3233ff86989
import Theorems.hex_73.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_full_4fee2338bcc2
import Theorems.hex_f2.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_full_935894b0c4a4
import Theorems.hex_b1.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBFinite_full_a62b2d10049c
import Theorems.hex_9d.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBGeneric_full_5970e19a3861
import Theorems.hex_aa.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBTorsionFree_full_e6d4f7fde531
import Theorems.hex_9d.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecIdealOfPrime_full_a1cfa439293b
import Theorems.hex_c1.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_full_f332b6da53ed
import Theorems.hex_41.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_full_3408a2e6d272
import Theorems.hex_47.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_full_7383cad05322
import Theorems.hex_89.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_full_884e12acb501
import Theorems.hex_db.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_full_3835caba40f9
import Theorems.hex_bf.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_full_44bafdd0e674


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace ChartFracSeparable
theorem _root_.solution (h : ChartPointSeparable.Statement) : ChartFracSeparable.Statement := by
  intro F _ _ n e I f t p _ K L _ _ _ _ _ _ _ _ _ _ hI hf _

  let S := MvPolynomial (Fin e × Fin n) F
  let O := Localization.AtPrime p
  let Sg := ChartInc I t e
  let CL := ChartLoc I t e p
  let φ : S →+* K := (algebraMap O K).comp (algebraMap S O)
  let _ : Algebra F K := (φ.comp (algebraMap F S)).toAlgebra
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u : Fin e × Fin n → K := fun q => φ (X q)
  let ψ : Sg →+* L := (algebraMap CL L).comp (algebraMap Sg CL)
  let mk : MvPolynomial (Fin n ⊕ Fin e × Fin n) F →+* Sg := Ideal.Quotient.mk (chartIncIdeal I t e)
  have hmk0 : ∀ P, P ∈ chartIncIdeal I t e → mk P = 0 := fun P hP => Ideal.Quotient.eq_zero_iff_mem.2 hP
  let η : Fin n → L := fun m => ψ (chartX I t e (X m))
  have hφinj : Function.Injective φ :=
    (IsFractionRing.injective O K).comp
      (IsLocalization.injective O (M := p.primeCompl) p.primeCompl_le_nonZeroDivisors)
  have hφ : ∀ a, φ a = aeval u a := by
    intro a
    have : φ = (aeval u : S →ₐ[F] K).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp; rfl) (fun q => by simp [u])
    rw [this]
    rfl

  have hψS : ∀ s : S, ψ (algebraMap S Sg s) = algebraMap K L (φ s) := by
    intro s
    simp only [ψ, φ, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply S Sg CL, IsScalarTower.algebraMap_apply S O CL,
      ← IsScalarTower.algebraMap_apply O CL L, IsScalarTower.algebraMap_apply O K L]
  have hmkS : ∀ s : S, mk (rename Sum.inr s) = algebraMap S Sg s :=
    fun s => rfl
  have hC : ∀ c : F, ψ (mk (C c)) = algebraMap F L c := by
    intro c
    rw [← rename_C Sum.inr, hmkS, hψS]
    rfl
  have hXl : ∀ m, ψ (mk (X (Sum.inl m))) = η m := by
    intro m
    show ψ (mk (X (Sum.inl m))) = ψ (mk (rename Sum.inl (X m)))
    rw [rename_X]
  have hXr : ∀ q, ψ (mk (X (Sum.inr q))) = algebraMap K L (u q) := by
    intro q
    rw [← rename_X Sum.inr, hmkS, hψS]

  have hψX : ∀ g, ψ (chartX I t e g) = aeval η g := by
    intro g
    have : ψ.comp (chartX I t e) = (aeval η : MvPolynomial (Fin n) F →ₐ[F] L).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by
        show ψ (mk (rename Sum.inl (C c))) = _
        rw [rename_C, hC]
        simp) (fun m => by simp [η])
    exact congrArg (fun r : MvPolynomial (Fin n) F →+* L => r g) this
  have hzero : ∀ g ∈ I ⊔ Ideal.span {linForm t - 1}, chartX I t e g = 0 := by
    intro g hg
    exact hmk0 _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
  have hIη : ∀ g ∈ I, aeval η g = 0 := fun g hg => by
    rw [← hψX, hzero g (Ideal.mem_sup_left hg), map_zero]

  have hU : ∀ i : Fin e, ∑ m, algebraMap K L (u (i, m)) * η m = 0 := by
    intro i
    have hmem : ∑ m, X (Sum.inr (i, m)) * X (Sum.inl m) ∈ chartIncIdeal I t e :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
    have := congrArg ψ (hmk0 _ hmem)
    rw [map_zero, map_sum, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, hXr, hXl]
  have hT : ∑ m, algebraMap F L (t m) * η m = 1 := by
    have h1 := hzero (linForm t - 1) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    rw [map_sub, map_one, sub_eq_zero] at h1
    have := congrArg ψ h1
    rw [map_one, hψX] at this
    rw [← this]
    simp [linForm]

  have hK : IntermediateField.adjoin F (Set.range u) = ⊤ := by
    have hmemS : ∀ s : S, φ s ∈ IntermediateField.adjoin F (Set.range u) := fun s => by
      rw [hφ]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨s, rfl⟩
    have hmemO : ∀ a : O, algebraMap O K a ∈ IntermediateField.adjoin F (Set.range u) := fun a => by
      obtain ⟨⟨s, s', hs'⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl a
      dsimp only
      have hs0 : φ s' ≠ 0 := fun h0 => hs' (by
        rw [hφinj (h0.trans (map_zero φ).symm)]
        exact p.zero_mem)
      have hspec := congrArg (algebraMap O K) (IsLocalization.mk'_spec O s ⟨s', hs'⟩)
      rw [map_mul] at hspec
      rw [eq_div_of_mul_eq hs0 hspec]
      exact div_mem (hmemS s) (hmemS s')
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    exact div_mem (hmemO a) (hmemO b)

  have hη : IntermediateField.adjoin K (Set.range η) = ⊤ := by
    set E := IntermediateField.adjoin K (Set.range η)
    have hmemSg : ∀ σ : Sg, ψ σ ∈ E := by
      intro σ
      obtain ⟨P, rfl⟩ : ∃ P, mk P = σ := Ideal.Quotient.mk_surjective σ
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [hC, IsScalarTower.algebraMap_apply F K L]
        exact E.algebraMap_mem _
      | add a b ha hb =>
        rw [map_add, map_add]
        exact add_mem ha hb
      | mul_X a v ha =>
        rw [map_mul, map_mul]
        refine mul_mem ha ?_
        rcases v with m | q
        · rw [hXl]
          exact IntermediateField.subset_adjoin K _ ⟨m, rfl⟩
        · rw [hXr]
          exact E.algebraMap_mem _
    have hmemCL : ∀ c : CL, algebraMap CL L c ∈ E := fun c => by
      obtain ⟨⟨σ, s⟩, rfl⟩ := IsLocalization.mk'_surjective
        (Algebra.algebraMapSubmonoid Sg p.primeCompl) c
      dsimp only
      obtain ⟨s0, hs0, hs⟩ := s.2
      have hne : ψ s.1 ≠ 0 := by
        rw [← hs]
        rw [hψS]
        refine (map_ne_zero _).2 fun h0 => hs0 ?_
        rw [hφinj (h0.trans (map_zero φ).symm)]
        exact p.zero_mem
      have hspec := congrArg (algebraMap CL L) (IsLocalization.mk'_spec CL σ s)
      rw [map_mul] at hspec
      rw [eq_div_of_mul_eq hne hspec]
      exact div_mem (hmemSg σ) (hmemSg _)
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := CL) y
    exact div_mem (hmemCL a) (hmemCL b)

  have halg : AlgebraicIndependent F u := by
    have hinj : Function.Injective (aeval u : S →ₐ[F] K) := fun a b hab =>
      hφinj (by rw [hφ, hφ]; exact hab)
    have h0 := (MvPolynomial.algebraicIndependent_X (Fin e × Fin n) F).map' hinj
    have hc : (⇑(aeval u : S →ₐ[F] K) ∘ X) = u := by
      funext q
      simp only [Function.comp_apply, aeval_X]
    rwa [hc] at h0
  exact h F n e K L u t η halg hK hη hU hT fun j₀ hj₀ =>
    Vertical.ChartPointTrdeg.full F L n e I f hI hf η j₀ hIη hj₀
end ChartFracSeparable
end GroundTheory.Heights₂.Heights
