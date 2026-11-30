-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.integral_image_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:40.514692+00:00
-- url     : https://prove2.me/submissions/5a3890d6-1f81-47f1-81c8-cdab1b1a4cdf

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
import Theorems.hex_1f.hex_65.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_hGL_mulVec_last
import Theorems.hex_8d.hex_f5.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_valuation_lt_one_of_div
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_one_sub_ne_zero
import Theorems.hex_dd.hex_ff.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_mem_of_div_sub_one
import Theorems.hex_e9.hex_68.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_hGL_div
import Theorems.hex_98.hex_f2.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_hGL_inv_div
import Theorems.hex_16.hex_ec.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_modulus_det_eq_one
import Theorems.hex_eb.hex_12.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_image_lat
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
theorem _root_.solution (hL0 : L0) (hL1 : L1) (μ : Measure F) [μ.IsAddHaarMeasure]
    (ψ : AddChar F ℂ) (hψ : PsiOK ψ) {k c : ℕ} {f : (Fin (k + 1) → F) → ℂ} (hfc : Continuous f)
    (hf : ∀ h : GL (Fin (k + 1)) F, Div (c + 1) ((h : Matrix (Fin (k + 1)) (Fin (k + 1)) F) - 1) →
      ∀ x, f ((h : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) = f x)
    (g : GL (Fin (k + 1)) F)
    (hg : Div (c + 1) ((g⁻¹ : GL (Fin (k + 1)) F) : Matrix (Fin (k + 1)) (Fin (k + 1)) F))
    {M : ℕ}
    (hM : (fun x => (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) '' lat F (k + 1) 0 ⊆
      lat F (k + 1) M) :
    ∫ x in (fun x => (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) '' lat F (k + 1) 0,
        ψ (-x (Fin.last k)) * f x ∂(Measure.pi fun _ => μ) =
      ∫ x in lat F (k + 1) M, ψ (-x (Fin.last k)) * f x ∂(Measure.pi fun _ => μ) := by
  haveI := Measures.sigmaCompactSpace F
  obtain ⟨hψc, hlat⟩ := hL0 F μ ψ hψ
  obtain ⟨hlat', hcv⟩ := hlat (k + 1)
  have hL1' := hL1 F μ ψ hψ (k + 1)
  set ν : Measure (Fin (k + 1) → F) := Measure.pi fun _ => μ with hν
  set G : (Fin (k + 1) → F) → ℂ := fun x => ψ (-x (Fin.last k)) * f x with hG
  set S := (fun x => (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ x) '' lat F (k + 1) 0 with hSdef
  set gi : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
    ((g⁻¹ : GL (Fin (k + 1)) F) : Matrix (Fin (k + 1)) (Fin (k + 1)) F) with hgi
  have hGc : Continuous G :=
    (hψc.comp (continuous_apply _).neg).mul hfc
  set Φ : (Fin (k + 1) → F) → (Fin (k + 1) → F) → ℂ := fun x ξ => ψ (ξ ⬝ᵥ (gi *ᵥ x)) * G x with hΦ
  have hgg : (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) * gi = 1 := by
    rw [hgi, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hgg' : gi * (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) = 1 := by
    rw [hgi, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hmemS : ∀ x, x ∈ S ↔ ∀ i, (gi *ᵥ x) i ∈ 𝒪[F] := fun x => by
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      have := hy i
      rw [pow_zero, one_mul] at this
      show (gi *ᵥ ((g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ y)) i ∈ 𝒪[F]
      rwa [Matrix.mulVec_mulVec, hgg', Matrix.one_mulVec]
    · intro h
      refine ⟨gi *ᵥ x, fun i => ?_, ?_⟩
      · rw [pow_zero, one_mul]
        exact h i
      · show (g : Matrix (Fin (k + 1)) (Fin (k + 1)) F) *ᵥ (gi *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec]
  have hgic : Continuous fun x : Fin (k + 1) → F => gi *ᵥ x :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hS : MeasurableSet S := by
    have : S = (fun x => gi *ᵥ x) ⁻¹' lat F (k + 1) 0 := by
      ext x
      rw [hmemS]
      simp [lat]
    rw [this]
    exact hgic.measurable (hlat' 0).2.2.1
  have hA := (hlat' 0).2.2.1
  have hB := (hlat' M).2.2.1
  set vol : ℝ := ν.real (lat F (k + 1) 0) with hvol
  have hvolpos : 0 < vol := (hlat' 0).2.2.2
  have h1 : ∀ x, ∫ ξ in lat F (k + 1) 0, Φ x ξ ∂ν = S.indicator (fun x => (vol : ℂ) * G x) x := by
    intro x
    simp only [hΦ]
    rw [integral_mul_const, hL1' (gi *ᵥ x)]
    by_cases hx : x ∈ S
    · rw [if_pos ((hmemS x).1 hx), Set.indicator_of_mem hx]
    · rw [if_neg (fun h => hx ((hmemS x).2 h)), Set.indicator_of_notMem hx, zero_mul]
  have h2 : ∫ x in lat F (k + 1) M, ∫ ξ in lat F (k + 1) 0, Φ x ξ ∂ν ∂ν =
      (vol : ℂ) * ∫ x in S, G x ∂ν := by
    simp_rw [h1]
    rw [setIntegral_indicator hS, Set.inter_eq_right.2 hM, integral_const_mul]
  have hΦc : Continuous (Function.uncurry Φ) := by
    refine (hψc.comp (Continuous.dotProduct continuous_snd
      (Continuous.matrix_mulVec continuous_const continuous_fst))).mul (hGc.comp continuous_fst)
  have hint : Integrable (Function.uncurry Φ) ((ν.restrict (lat F (k + 1) M)).prod
      (ν.restrict (lat F (k + 1) 0))) := by
    rw [Measure.prod_restrict]
    exact hΦc.continuousOn.integrableOn_compact ((hlat' M).1.prod (hlat' 0).1)
  have h3 := integral_integral_swap hint
  have h4 : ∀ ξ ∈ lat F (k + 1) 0, ∫ x in lat F (k + 1) M, Φ x ξ ∂ν =
      ∫ x in lat F (k + 1) M, G x ∂ν := by
    intro ξ hξ
    set η : Fin (k + 1) → F := ξ ᵥ* gi with hηdef
    have hη : ∀ j, ∃ t ∈ 𝒪[F], η j = (uniformizer F : F) ^ (c + 1) * t := by
      intro j
      choose y hy e using hg
      refine ⟨∑ i, ξ i * y i j, Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (hy i j), ?_⟩
      · have := hξ i
        rwa [pow_zero, one_mul] at this
      · rw [Finset.mul_sum]
        simp only [hηdef, Matrix.vecMul, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show gi i j = _ from e i j]
        ring
    have hv : ValuativeRel.valuation F (η (Fin.last k)) < 1 := by
      obtain ⟨t, ht, e⟩ := hη (Fin.last k)
      exact valuation_lt_one_of_div ht e
    have hu := one_sub_ne_zero hv
    have hd := hGL_div hη hu
    have hd' := hGL_inv_div hη hv hu
    have h₁ := mem_of_div_sub_one hd
    have h₂ := mem_of_div_sub_one hd'
    have hc := hcv (hGL η hu) (lat F (k + 1) M) G hB
    rw [image_lat _ h₁ h₂, modulus_det_eq_one _ h₁ h₂] at hc
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul] at hc
    rw [hc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show Φ x ξ = G _
    simp only [hΦ, hG]
    rw [hf _ hd, hGL_mulVec_last, ← mul_assoc, ← AddChar.map_add_eq_mul, Matrix.dotProduct_mulVec]
    congr 2
    ring
  have h5 : ∫ ξ in lat F (k + 1) 0, ∫ x in lat F (k + 1) M, Φ x ξ ∂ν ∂ν =
      (vol : ℂ) * ∫ x in lat F (k + 1) M, G x ∂ν := by
    rw [setIntegral_congr_fun hA h4, setIntegral_const, Complex.real_smul]
  have hne : (vol : ℂ) ≠ 0 := by exact_mod_cast hvolpos.ne'
  exact mul_left_cancel₀ hne (h2.symm.trans (h3.trans h5))
end GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
