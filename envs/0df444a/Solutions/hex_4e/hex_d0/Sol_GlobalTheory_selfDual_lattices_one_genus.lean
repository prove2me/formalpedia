-- Prove2me | solution 1 for GlobalTheory.selfDual_lattices_one_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:09:57.470923+00:00
-- url     : https://prove2.me/submissions/9d3c87ad-e56d-419d-a3b0-0ae611621d24

import Mathlib
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemIffForallMemLocalizeRingOfIntegers
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Theorems.hex_4f.hex_ea.Thm_GlobalTheory_SelfDualGenus_exists_isLocalIsometry_of_modular
import Theorems.hex_00.hex_e5.Thm_GlobalTheory_SelfDualGenus_one_genus_of_modular
import Theorems.hex_94.hex_c7.Thm_GlobalTheory_SelfDualGenus_congr_of_modular
import Theorems.hex_a0.hex_07.Thm_GlobalTheory_SelfDualGenus_cc_mem_inv_mul_different
import Theorems.hex_97.hex_2b.Thm_GlobalTheory_SelfDualGenus_modular_of_perfect
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_c8.hex_03.Thm_GlobalTheory_Published_Landherr_congr_of_signature
import Theorems.hex_c0.hex_78.Thm_GlobalTheory_coe_different_ne_zero
import Theorems.hex_08.hex_e3.Thm_GlobalTheory_mem_one_fractionalIdeal_iff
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped Matrix TensorProduct nonZeroDivisors ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LocalLattice
noncomputable section
open GlobalTheory
open SelfDualGenus
namespace GlobalTheory
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)] {r : ℕ}
    {G G' : Matrix (Fin r) (Fin r) E} (hG : ∀ a b, cc (G a b) = G b a)
    (hG' : ∀ a b, cc (G' a b) = G' b a) (hd : G.det ≠ 0) (hd' : G'.det ≠ 0)
    {L L' : Submodule (𝓞 E) (Fin r → E)}
    (hL : ReciprocityTheory.MultiplicativeHeights.IsLattice L) (hL' : ReciprocityTheory.MultiplicativeHeights.IsLattice L')
    (hdual : ((∀ x, x ∈ L ↔ ∀ y ∈ L, IsIntegral ℤ (herm G x y)) ∧
        ∀ x, x ∈ L' ↔ ∀ y ∈ L', IsIntegral ℤ (herm G' x y)) ∨
      ∃ ξ : E, ξ ≠ 0 ∧ cc ξ = -ξ ∧
        ((∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, EFf ξ G x y = k) ∧
          ∀ φ : L →+ ℤ, ∃ x ∈ L, ∀ y : L, (φ y : ℚ) = EFf ξ G x y) ∧
        ((∀ x ∈ L', ∀ y ∈ L', ∃ k : ℤ, EFf ξ G' x y = k) ∧
          ∀ φ : L' →+ ℤ, ∃ x ∈ L', ∀ y : L', (φ y : ℚ) = EFf ξ G' x y)) :
    (∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
      ∃ γ : GL (Fin r) (LocAlg v), IsLocalIsometry v G L G' L' γ) ∧
    (G' = G → ∃ γ : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), GL (Fin r) (LocAlg v),
      (∀ v, IsLocalIsometry v G L G L' (γ v)) ∧ {v | γ v ≠ 1}.Finite) ∧
    (Published.Landherr → Published.HasseNormSt →
      ∀ Ψ : Set (E →+* ℂ), (∀ τ : E →+* ℂ, τ ∈ Ψ ∨ ComplexEmbedding.conjugate τ ∈ Ψ) →
      (∀ τ ∈ Ψ, ∃ p : ℕ,
        (∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.det ≠ 0 ∧
          gram τ G Q = Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) ∧
        ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.det ≠ 0 ∧
          gram τ G' Q = Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)) →
      ∃ P : Matrix (Fin r) (Fin r) E, P.det ≠ 0 ∧ G' = Pᵀ * G * P.map cc) := by
  obtain ⟨𝔟, h𝔟, hc, hmod, hmod'⟩ : ∃ 𝔟 : FractionalIdeal (𝓞 E)⁰ E, 𝔟 ≠ 0 ∧ (∀ z ∈ 𝔟, cc z ∈ 𝔟) ∧
      (∀ x, x ∈ L ↔ ∀ y ∈ L, herm G x y ∈ 𝔟) ∧ ∀ x, x ∈ L' ↔ ∀ y ∈ L', herm G' x y ∈ 𝔟 := by
    rcases hdual with ⟨h, h'⟩ | ⟨ξ, hξ0, hξ, h, h'⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp only [mem_one_fractionalIdeal_iff]
      exact ⟨fun _ => isIntegral_cc, h, h'⟩
    · exact ⟨_, inv_ne_zero (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hξ0)
        coe_different_ne_zero), cc_mem_inv_mul_different hξ, modular_of_perfect hξ0 hd hL h,
        modular_of_perfect hξ0 hd' hL' h'⟩
  refine ⟨exists_isLocalIsometry_of_modular h𝔟 hc hG hG' hd hd' hL hL' hmod hmod', ?_,
    fun H H' Ψ hΨ hs => congr_of_modular H H' h𝔟 hc hG hG' hd hd' hL hL' hmod hmod'
      (Published.Landherr.congr_of_signature Ψ hΨ hs)⟩
  rintro rfl
  exact one_genus_of_modular h𝔟 hc hG hd hL hL' hmod hmod'
end GlobalTheory
