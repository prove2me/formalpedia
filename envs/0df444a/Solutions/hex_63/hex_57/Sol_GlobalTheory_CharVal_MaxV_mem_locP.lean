-- Prove2me | solution 1 for GlobalTheory.CharVal.MaxV.mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:15:51.442759+00:00
-- url     : https://prove2.me/submissions/7743d575-da4e-4b43-9143-0ed1bb4f81ff

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Theorems.hex_24.hex_23.Thm_GlobalTheory_CharVal_intAt_iff
import Theorems.hex_5f.hex_7f.Thm_P2M_GlobalTheory_CharVal_mem_locP__2902ad707683
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain in
open scoped Pointwise in
variable {E : Type} [Field E] [NumberField E] in
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)} in
private lemma valuation_algebraMap_eq_one_of_notMem' {s : 𝓞 E} (hs : s ∉ P.asIdeal) :
    P.valuation E (algebraMap (𝓞 E) E s) = 1 :=
  le_antisymm (P.valuation_le_one s) (not_lt.1 fun h => hs ((P.valuation_lt_one_iff_mem s).1 h))
end GlobalTheory.CharVal
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
namespace GlobalTheory.CharVal
namespace _root_.GlobalTheory.CharVal.MaxV
theorem _root_.solution (h : _root_.GlobalTheory.CharVal.MaxV P I γ) (h0 : γ ≠ 0) (x : E) :
    x ∈ _root_.Formalism.HermitianLatticesTheory.localization₂ P.asIdeal I ↔ P.valuation E x ≤ γ := by
  rw [_root_.GlobalTheory.CharVal.mem_locP']
  constructor
  · rintro ⟨s, hs, hsx⟩
    have := h.1 _ hsx
    rwa [Algebra.smul_def, map_mul, valuation_algebraMap_eq_one_of_notMem' hs, one_mul] at this
  · intro hx
    obtain ⟨a, ha, hγ⟩ := h.2
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact h0 (by rw [← hγ, map_zero])
    have hint : _root_.Formalism.L2.Col.IntAt P (x / a) := by
      rw [_root_.GlobalTheory.CharVal.intAt_iff, map_div₀, hγ]
      exact (div_le_one₀ (zero_lt_iff.2 h0)).2 hx
    obtain ⟨r, s, hs, hsr⟩ := hint
    refine ⟨s, hs, ?_⟩
    have hsx : s • x = r • a := by
      rw [Algebra.smul_def, Algebra.smul_def, ← hsr, mul_assoc, div_mul_cancel₀ x ha0]
    rw [hsx]
    exact I.smul_mem r ha
end _root_.GlobalTheory.CharVal.MaxV
end GlobalTheory.CharVal
