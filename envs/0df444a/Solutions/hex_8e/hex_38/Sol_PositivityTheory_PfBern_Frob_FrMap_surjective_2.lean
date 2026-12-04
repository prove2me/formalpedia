-- Prove2me | solution 2 for PositivityTheory.PfBern.Frob.FrMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:30:17.005522+00:00
-- url     : https://prove2.me/submissions/79a2e669-6d89-47db-949f-ce640eb6ad29

import Mathlib
import Definitions.hex_1c.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_FrobeniusReciprocity_TrivSymmApply
import Definitions.hex_12.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousSectionQuotientStatement
import Definitions.hex_34.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_HaarDistr
import Definitions.hex_15.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzBruhatCharacterIntegralOneStatement
import Definitions.hex_b3.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnimodularHaarRightInvariantStatement
import Definitions.hex_62.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_FrobProof
import Theorems.hex_f4.hex_71.Thm_PositivityTheory_PfBern_Frob_pull_symm_pull
import Theorems.hex_bd.hex_eb.Thm_PositivityTheory_PfBern_Frob_pull_pull_symm
import Theorems.hex_76.hex_2f.Thm_PositivityTheory_PfBern_Frob_int_chi_left
import Theorems.hex_ec.hex_6a.Thm_PositivityTheory_PfBern_Frob_exists_schwartz_integral_one
import Theorems.hex_01.hex_4a.Thm_PositivityTheory_PfBern_Frob_span_fap
import Theorems.hex_b4.hex_89.Thm_PositivityTheory_PfBern_Frob_intG_tens
import Theorems.hex_58.hex_e1.Thm_GlobalTheory_T_unimodular_haar_right_invariant
import Theorems.hex_78.hex_9b.Thm_PositivityTheory_PfBern_Frob_factor_intB
import Theorems.hex_b2.hex_ce.Thm_PositivityTheory_PfBern_Frob_intB_apply
import Theorems.hex_be.hex_ad.Thm_PositivityTheory_PfBern_Frob_mem_eqv
import Theorems.hex_6e.hex_9d.Thm_PositivityTheory_PfBern_Frob_rtr_apply
import Theorems.hex_e7.hex_b3.Thm_PositivityTheory_PfBern_Frob_tens_induction
import Theorems.hex_2a.hex_e0.Thm_PositivityTheory_PfBern_Frob_triv_apply
import Theorems.hex_cf.hex_19.Thm_PositivityTheory_PfBern_Frob_triv_symm_apply
import Theorems.hex_d2.hex_02.Thm_PositivityTheory_RgUd_T2_HaarDistr_mulLC_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.PfBern.Frob.intB_apply
attribute [local simp] PositivityTheory.PfBern.Frob.rtr_apply
attribute [local simp] PositivityTheory.PfBern.Frob.triv_apply
attribute [local simp] PositivityTheory.PfBern.Frob.triv_symm_apply
attribute [local simp] PositivityTheory.RgUd.T2.HaarDistr.mulLC_apply



set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.Measure GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Frob
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [LocallyCompactSpace H]
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]
  {p : X → G ⧸ H} (hp : ∀ (g : G) (x : X), p (g • x) = g • p x) (σ : Sec H)
  (hpc : Continuous p) (μH : Measure H) [μH.IsHaarMeasure] [LocallyCompactSpace (Fib p)]
  (μG : Measure G) [μG.IsHaarMeasure] (χ : G →* ℂˣ)
namespace PositivityTheory.PfBern.Frob
theorem _root_.solution (uG : IsUnimod G) (uH : IsUnimod H)
    (hχ : Continuous fun g => (χ g : ℂ)) (α0 : SB G)
    (hα0 : ∫ g, (α0 : G → ℂ) g * (χ g : ℂ) ∂μG = 1) :
    Function.Surjective (FrMap hp σ hpc μH μG χ uG uH hχ α0 hα0) := by
  intro η
  haveI := GlobalTheory.T.unimodular_haar_right_invariant G uG μG
  obtain ⟨b0, hb0⟩ := exists_schwartz_integral_one μH
  let Ψ := triv hp σ hpc
  let Lη : SB (G × Fib p) →ₗ[ℂ] ℂ := (η : Distr (Fib p)) ∘ₗ intG μG χ hχ
  have hL : ∀ α φ, Lη (tens α φ) =
      (∫ g, (α : G → ℂ) g * (χ g : ℂ) ∂μG) * (η : Distr (Fib p)) φ := by
    intro α φ
    show (η : Distr (Fib p)) (intG μG χ hχ (tens α φ)) = _
    rw [intG_tens, LinearMap.map_smul, smul_eq_mul]
  let M : SB (X × H) →ₗ[ℂ] ℂ := Lη ∘ₗ pullHomeo Ψ.symm
  have hM : ∀ (h0 : H) (F : SB (X × H)), M (rtr h0 F) = M F := by
    intro h0 F
    have key2 : (M ∘ₗ rtr h0 ∘ₗ pullHomeo Ψ - Lη) (pullHomeo Ψ.symm F) ∈
        (⊥ : Submodule ℂ ℂ) := by
      refine tens_induction _ ⊥ _ (fun α φ _ => ?_)
      rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
      have e : rtr h0 (pullHomeo Ψ (tens α φ)) =
          pullHomeo Ψ (tens (pullHomeo (Homeomorph.mulRight (h0 : G)) α) (translF hp h0 φ)) := by
        apply Subtype.ext
        funext q
        simp [Ψ, translF_apply, fibSmul_fibSmul, mul_assoc]
      show Lη (pullHomeo Ψ.symm (rtr h0 (pullHomeo Ψ (tens α φ)))) = Lη (tens α φ)
      rw [e, pull_pull_symm, hL, hL, (η.2 h0 φ)]
      have e2 : ∫ g, ((pullHomeo (Homeomorph.mulRight (h0 : G)) α : SB G) : G → ℂ) g *
          (χ g : ℂ) ∂μG = (χ ((h0 : G)⁻¹) : ℂ) * ∫ g, (α : G → ℂ) g * (χ g : ℂ) ∂μG := by
        have := int_chi_right μG χ α ((h0 : G)⁻¹)
        simpa using this
      have hu : (χ ((h0 : G)⁻¹) : ℂ) * (χ (h0 : G) : ℂ) = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      rw [e2]
      calc (χ ((h0 : G)⁻¹) : ℂ) * (∫ g, (α : G → ℂ) g * (χ g : ℂ) ∂μG) *
            (((χ.comp H.subtype) h0 : ℂˣ) * (η : Distr (Fib p)) φ)
          = ((χ ((h0 : G)⁻¹) : ℂ) * (χ (h0 : G) : ℂ)) *
            ((∫ g, (α : G → ℂ) g * (χ g : ℂ) ∂μG) * (η : Distr (Fib p)) φ) := by
            simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
            ring
        _ = _ := by rw [hu, one_mul]
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at key2
    simp only [LinearMap.comp_apply, pull_symm_pull] at key2
    exact key2
  let ξ0 : Distr X := M ∘ₗ tensL b0
  have hfac : ∀ F, M F = ξ0 (intB μH (fun _ => (1 : ℂ)) continuous_const F) :=
    fun F => factor_intB μH uH b0 hb0 M hM F
  have hξ0 : ∀ α φ, ξ0 (fap hp σ hpc μH α φ) =
      (∫ g, (α : G → ℂ) g * (χ g : ℂ) ∂μG) * (η : Distr (Fib p)) φ := by
    intro α φ
    show ξ0 (intB μH (fun _ => (1 : ℂ)) continuous_const (pullHomeo Ψ (tens α φ))) = _
    rw [← hfac]
    show Lη (pullHomeo Ψ.symm (pullHomeo Ψ (tens α φ))) = _
    rw [pull_pull_symm, hL]
  have hmem : ξ0 ∈ eqv X χ := by
    rw [mem_eqv]
    intro g f
    have : ξ0 ∘ₗ transl g = (χ g : ℂ) • ξ0 := by
      apply LinearMap.ext_on_range (span_fap hp σ hpc μH)
      rintro ⟨α, φ⟩
      show ξ0 (transl g (fap hp σ hpc μH α φ)) = (χ g : ℂ) * ξ0 (fap hp σ hpc μH α φ)
      rw [transl_fap, hξ0, hξ0, int_chi_left]
      ring
    exact LinearMap.congr_fun this f
  refine ⟨⟨ξ0, hmem⟩, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro φ
  show ξ0 (fap hp σ hpc μH α0 φ) = (η : Distr (Fib p)) φ
  rw [hξ0, hα0, one_mul]
end PositivityTheory.PfBern.Frob
