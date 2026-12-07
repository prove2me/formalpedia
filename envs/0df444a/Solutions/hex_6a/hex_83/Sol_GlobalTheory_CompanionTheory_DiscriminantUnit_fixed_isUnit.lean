-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiscriminantUnit.fixed_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:21:41.646204+00:00
-- url     : https://prove2.me/submissions/566993dc-1244-4e8c-91e9-d09a410777a3

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_d6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFour
import Theorems.hex_79.hex_37.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_trace_tensor
import Theorems.hex_79.hex_c4.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_scalar_mem
import Theorems.hex_55.hex_9f.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_trace_mem
import Theorems.hex_fd.hex_d6.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_half_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_71.Thm_GlobalTheory_FockCompare_SymplVal_trace_tensor
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiscriminantUnit
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.CompanionTheory.DiscriminantUnit
theorem _root_.solution {d : ℕ} {bs : Module.Basis (Fin d) F E} {v : HeightOneSpectrum (𝓞 F)}
    {S : Subring (Fv F v ⊗[F] E)} {σS : S →+* S} {ϖ : v.adicCompletionIntegers F}
    (hH : QuadHyp σ bs v S σS ϖ) (hϖ : algebraMap (Fv F v) (Fv F v ⊗[F] E) ϖ ∈ S) (a : S) (ha : σS a = a)
    (hn : a ∉ lev (⟨_, hϖ⟩ : S) 1) : IsUnit a := by
  obtain ⟨hcm, hI, hcar, hsig, hϖ0, hϖ1, hϖd, hϖc⟩ := hH
  have h20 : (2 : Fv F v) ≠ 0 := by
    have h := (algebraMap F (Fv F v)).injective.ne (two_ne_zero (α := F))
    rwa [map_ofNat, map_zero] at h
  have e2 : algebraMap (Fv F v) (Fv F v ⊗[F] E) (2 : Fv F v)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap (Fv F v) (Fv F v ⊗[F] E)) 2, ← map_mul, inv_mul_cancel₀ h20, map_one]
  have hfix : sigR (Fv F v) σ (a : Fv F v ⊗[F] E) = a := by rw [← hsig, ha]
  have hc1 := trace_tensor (Fv F v) hcm (a : Fv F v ⊗[F] E)
  rw [hfix] at hc1
  set c : Fv F v := (2 : Fv F v)⁻¹ * Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (a : Fv F v ⊗[F] E) with hc
  have hcO : c ∈ v.adicCompletionIntegers F := mul_mem (half_mem hI) (trace_mem hcar a.2)
  have hac : (a : Fv F v ⊗[F] E) = algebraMap (Fv F v) (Fv F v ⊗[F] E) c := by
    rw [hc, map_mul, hc1, ← two_mul, ← mul_assoc, e2, one_mul]
  by_cases hlt : ‖c‖ < 1
  · exfalso
    apply hn
    obtain ⟨c', hc'⟩ := hϖd ⟨c, hcO⟩ hlt
    have hc'' : c = (ϖ : Fv F v) * (c' : Fv F v) := congrArg Subtype.val hc'
    refine Ideal.mem_span_singleton'.2 ⟨⟨_, scalar_mem hcar c'.2⟩, Subtype.ext ?_⟩
    rw [pow_one, Subring.coe_mul, hac, hc'', map_mul, mul_comm]
  · have hle : ‖c‖ ≤ 1 := by
      have h := hcO
      rwa [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff] at h
    have h1 : ‖c‖ = 1 := le_antisymm hle (not_lt.1 hlt)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have hinvO : c⁻¹ ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff, norm_inv, h1,
        inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, scalar_mem hcar hinvO⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, hac]
    show algebraMap (Fv F v) (Fv F v ⊗[F] E) c * algebraMap (Fv F v) (Fv F v ⊗[F] E) c⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
end GlobalTheory.CompanionTheory.DiscriminantUnit
