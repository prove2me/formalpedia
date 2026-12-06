-- Prove2me | solution 1 for GlobalTheory.UnitCut.cutU_mem_congN
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:36.902514+00:00
-- url     : https://prove2.me/submissions/4a2eb20f-28dc-440d-a2f4-fa6b954b841c

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_b7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpenCharacterEqOneOfIntegralUnitOneAtRamified
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_03.hex_c6.Thm_GlobalTheory_Mem_ReadEx_inv_mul_mul_nat
import Theorems.hex_5f.hex_38.Thm_GlobalTheory_Mem_ReadEx_mem_congN_iff
import Theorems.hex_40.hex_f0.Thm_GlobalTheory_TwistPlaces_intValuation_eq_one
import Theorems.hex_e5.hex_51.Thm_GlobalTheory_TwistPlaces_valued_int
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_UnitCut_afIso_cutU
import Theorems.hex_7a.hex_a1.Thm_GlobalTheory_UnitCut_cutU_mem_intU
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_UnitCut_natCast_notMem_of_under
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.UnitCut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.Mem.Col2 (afIso mem_rInt_iff mem_suppAt_iff)
section Cut
end Cut
end GlobalTheory.UnitCut
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnitCut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.Mem.Col2 (afIso mem_rInt_iff mem_suppAt_iff)
theorem solution (x : (AfE F E)ˣ) (hx : x ∈ intU F E) {N : ℕ} (hN : 0 < N) :
    cutU x hx {P | (N : 𝓞 F) ∉ (P.under (𝓞 F)).asIdeal} ∈ congN F E N := by
  rw [GlobalTheory.Mem.ReadEx.mem_congN_iff]
  refine ⟨cutU_mem_intU x hx _, (afIso F E).symm (algebraMap E _ (N : E)⁻¹ *
    (afIso F E (cutU x hx {P | (N : 𝓞 F) ∉ (P.under (𝓞 F)).asIdeal} : AfE F E) - 1)), ?_, ?_⟩
  · rw [mem_rInt_iff, RingEquiv.apply_symm_apply]
    intro P
    show Valued.v ((algebraMap E (FiniteAdeleRing (𝓞 E) E) (N : E)⁻¹) P *
      (afIso F E (cutU x hx {P | (N : 𝓞 F) ∉ (P.under (𝓞 F)).asIdeal} : AfE F E) P - 1)) ≤ 1
    rw [afIso_cutU]
    by_cases h : (N : 𝓞 F) ∉ (P.under (𝓞 F)).asIdeal
    · have h3 : Valued.v ((algebraMap E (FiniteAdeleRing (𝓞 E) E) (N : E)⁻¹) P) = 1 := by
        change Valued.v (algebraMap E (P.adicCompletion E) (N : E)⁻¹) = 1
        rw [map_inv₀, map_inv₀, ← map_natCast (algebraMap (𝓞 E) E), GlobalTheory.TwistPlaces.valued_int,
          GlobalTheory.TwistPlaces.intValuation_eq_one P (natCast_notMem_of_under h), inv_one]
      have h4 : P ∈ {P : HeightOneSpectrum (𝓞 E) | (N : 𝓞 F) ∉ (P.under (𝓞 F)).asIdeal} := h
      rw [if_pos h4, map_mul, h3, one_mul]
      exact Valuation.map_sub_le _ (int_val hx P) (by rw [map_one])
    · have h4 : P ∉ {P : HeightOneSpectrum (𝓞 E) | (N : 𝓞 F) ∉ (P.under (𝓞 F)).asIdeal} := h
      rw [if_neg h4, sub_self, mul_zero, map_zero]
      exact zero_le'
  · apply (afIso F E).injective
    rw [map_mul, RingEquiv.apply_symm_apply, map_natCast, GlobalTheory.Mem.ReadEx.inv_mul_mul_nat hN, map_sub, map_one]
