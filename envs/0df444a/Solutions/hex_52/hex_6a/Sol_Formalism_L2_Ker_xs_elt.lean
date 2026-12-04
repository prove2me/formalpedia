-- Prove2me | solution 1 for Formalism.L2.Ker.xs_elt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:15:12.455667+00:00
-- url     : https://prove2.me/submissions/843c2d47-6711-49c7-b7cc-2f1eb7b830ef

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Theorems.hex_2d.hex_43.Thm_Formalism_L2_Ker_xs_den
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ce.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_val_R
import Theorems.hex_e9.hex_ca.Thm_Formalism_L2_Ker_qu_tow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.UG Formalism.UG.P Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : E)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), P.asIdeal.under (𝓞 F) = v.asIdeal → P.valuation E a ≤ 1) :
    ∃ t : RInt F E, (t : AfE F E) = a ⊗ₜ[F] Formalism.L2.G.sgl F v 1 ∧
      ∀ P : HeightOneSpectrum (𝓞 E), P.valuation E a < 1 → t ∈ P.asIdeal.map (toRInt F E) := by
  obtain ⟨d, r, hd, hr⟩ := xs_den v a h
  have hval : Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d)) = 1 := by
    rw [AdeleIntA.val_R, intValuation_eq_one_iff_mem_primeCompl]
    exact Ideal.mem_primeCompl_iff.mpr hd
  have ha0 : algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval
    exact zero_ne_one hval
  have hc : (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d))⁻¹ ∈ v.adicCompletionIntegers F := by
    rw [mem_adicCompletionIntegers, map_inv₀, hval, inv_one]
  refine ⟨toRInt F E r * ⟨(1 : E) ⊗ₜ[F] Formalism.L2.G.sgl F v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d))⁻¹, qu_right _ (qu_sgl_int v _ hc)⟩,
    ?_, fun P hP => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)⟩
  · show ((algebraMap (𝓞 E) E r) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) *
      ((1 : E) ⊗ₜ[F] Formalism.L2.G.sgl F v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F d))⁻¹) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← hr, qu_tow, ← Algebra.smul_def, TensorProduct.smul_tmul, ← map_smul, Algebra.smul_def,
      mul_inv_cancel₀ ha0]
  · rw [← valuation_lt_one_iff_mem (K := E)]
    show P.valuation E (algebraMap (𝓞 E) E r) < 1
    rw [← hr, map_mul]
    calc P.valuation E (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) d)) * P.valuation E a ≤ 1 * P.valuation E a :=
          mul_le_mul' (P.valuation_le_one _) le_rfl
      _ = P.valuation E a := one_mul _
      _ < 1 := hP
end Formalism.L2.Ker
