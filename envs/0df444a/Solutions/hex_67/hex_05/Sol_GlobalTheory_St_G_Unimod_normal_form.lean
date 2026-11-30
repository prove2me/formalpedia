-- Prove2me | solution 1 for GlobalTheory.St.G.Unimod.normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:53:01.349926+00:00
-- url     : https://prove2.me/submissions/0a02a17a-62d4-4dd8-af03-f260e3ace8e4

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_da.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryOfSelfDualAtPlace
import Theorems.hex_26.hex_fb.Thm_GlobalTheory_St_G_Unimod_sigR_sigR
import Theorems.hex_9d.hex_45.Thm_GlobalTheory_St_G_Unimod_exists_trace
import Theorems.hex_fa.hex_59.Thm_GlobalTheory_St_G_Unimod_exists_isUnit_sub
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_be.hex_5a.Thm_GlobalTheory_QuadraticEtale_exists_add_eq_one
import Theorems.hex_91.hex_65.Thm_GlobalTheory_QuadraticEtale_exists_isUnit_sub
import Theorems.hex_90.hex_37.Thm_GlobalTheory_SelfDualGenus_finite_residueField_adicCompletionIntegers
import Theorems.hex_06.hex_4c.Thm_GlobalTheory_SelfDualGenus_isAdicComplete_adicCompletionIntegers
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Unimod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E)
namespace GlobalTheory.St.G.Unimod
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hfix : ∀ x, σ x = x → x ∈ (algebraMap F E).range)
    (hun : ∀ P : Ideal (𝓞 E), P.IsMaximal → ∃ θ t : 𝓞 E, (t : E) = σ θ ∧ θ - t ∉ P) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) (intV E v))
    (hG : ∀ a b, (sigR σ (v.adicCompletion F)).restrict _ _ (sigR_mem v σ) (G a b) = G b a)
    (hd : IsUnit G.det) : ∃ P : Matrix (Fin n) (Fin n) (intV E v), IsUnit P.det ∧
      G = Pᵀ * P.map ((sigR σ (v.adicCompletion F)).restrict _ _ (sigR_mem v σ)) := by
  haveI := SelfDualGenus.isAdicComplete_adicCompletionIntegers v
  haveI := SelfDualGenus.finite_residueField_adicCompletionIntegers v
  letI := (baseMap E v).toAlgebra
  have hc : ∀ x : intV E v, (sigR σ (v.adicCompletion F)).restrict _ _ (sigR_mem v σ)
      ((sigR σ (v.adicCompletion F)).restrict _ _ (sigR_mem v σ) x) = x :=
    fun x => Subtype.ext (sigR_sigR v σ hσ x)
  have hgal := exists_isUnit_sub v σ hσ hfix hun
  refine UnramifiedHermitian.exists_eq_transpose_mul_map_of_henselian
    (R₀ := v.adicCompletionIntegers F) _ hc (fun a => Subtype.ext ?_) (fun x hx => ?_) hgal hG hd
  · change σ 1 ⊗ₜ[F] (a : v.adicCompletion F) = 1 ⊗ₜ[F] (a : v.adicCompletion F)
    rw [map_one]
  · obtain ⟨w, hw⟩ := QuadraticEtale.exists_add_eq_one _ hc hgal
    obtain ⟨a, ha⟩ := exists_trace v σ hσ hfix (x * w).2
    refine ⟨a, ?_⟩
    have : baseMap E v a = x * w +
        (sigR σ (v.adicCompletion F)).restrict _ _ (sigR_mem v σ) (x * w) := Subtype.ext ha
    rw [map_mul, hx, ← mul_add, hw, mul_one] at this
    exact this
end GlobalTheory.St.G.Unimod
