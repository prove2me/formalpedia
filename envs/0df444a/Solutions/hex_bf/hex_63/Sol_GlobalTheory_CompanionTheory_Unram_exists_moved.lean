-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unram.exists_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:38:55.750176+00:00
-- url     : https://prove2.me/submissions/ff1c0e21-2887-4329-81c2-8422ba30ca75

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_e3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB
import Theorems.hex_18.hex_74.Thm_GlobalTheory_CompanionTheory_Unram_sub_mem_span_pow
import Theorems.hex_58.hex_37.Thm_GlobalTheory_CompanionTheory_Unram_residue_card_facts
import Theorems.hex_16.hex_aa.Thm_GlobalTheory_CompanionTheory_Unram_uniformiser_of_unramified
import Theorems.hex_6c.hex_5d.Thm_GroundTheory_LocalField_isDiscreteValuationRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unram
variable (k E : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E]
variable {k E}
namespace GlobalTheory.CompanionTheory.Unram
theorem _root_.solution (hU : IsUnramifiedLoc k E) (τ : E ≃ₐ[k] E) (hτ : τ ≠ 1)
    (hval : ∀ x : E, valuation E (τ x) = valuation E x) :
    ∃ x : E, x ∈ intO E ∧ valuation E (τ x - x) = 1 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨π, -, hπE⟩ := uniformiser_of_unramified hU
  obtain ⟨hπ1, hπ0, hπmax⟩ := hπE
  haveI := GroundTheory.LocalField.isDiscreteValuationRing E
  have hint : ∀ x : 𝒪[E], ((τ : E →+* E).comp (𝒪[E]).subtype) x ∈ 𝒪[E] := by
    intro x
    show valuation E (τ x) ≤ 1
    rw [hval]
    exact x.2
  let τO : 𝒪[E] →+* 𝒪[E] := ((τ : E →+* E).comp (𝒪[E]).subtype).codRestrict 𝒪[E] hint
  have hτO : ∀ x : 𝒪[E], ((τO x : 𝒪[E]) : E) = τ x := fun x => rfl
  let πO : 𝒪[E] := ⟨algebraMap k E π, hπ1.le⟩
  have hτπ : τO πO = πO := Subtype.ext (by rw [hτO]; exact τ.commutes π)
  have hspan : ∀ y : 𝒪[E], valuation E (y : E) < 1 → y ∈ Ideal.span {πO} := by
    intro y hy
    rw [Ideal.mem_span_singleton']
    have hle := hπmax _ hy
    refine ⟨⟨(y : E) / algebraMap k E π, ?_⟩, ?_⟩
    · show valuation E ((y : E) / algebraMap k E π) ≤ 1
      rw [div_eq_mul_inv, map_mul, map_inv₀]
      calc valuation E (y : E) * (valuation E (algebraMap k E π))⁻¹
          ≤ valuation E (algebraMap k E π) * (valuation E (algebraMap k E π))⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hπ0)
    · exact Subtype.ext (div_mul_cancel₀ (y : E) hπ0)
  obtain ⟨q, hq1, hq2⟩ := residue_card_facts E
  have hqmem : (q : 𝒪[E]) ∈ Ideal.span {πO} := hspan _ (by simpa using hq1)
  have hpowmem : ∀ x : 𝒪[E], x ^ q - x ∈ Ideal.span {πO} := fun x => hspan _ (hq2 x)
  have h1 : ∀ x : 𝒪[E], τO x - x ∈ Ideal.span {πO} := by
    intro x
    apply hspan
    have hle : valuation E ((τO x - x : 𝒪[E]) : E) ≤ 1 := (τO x - x).2
    exact lt_of_le_of_ne hle (hcon x x.2)
  have hnt : Ideal.span {πO} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have := (Valuation.integer.integers (valuation E)).isUnit_iff_valuation_eq_one.mp hu
    exact (ne_of_lt hπ1) this
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {πO}) hnt
  have hall : ∀ x : 𝒪[E], τO x = x := by
    intro x
    have hmem : τO x - x ∈ ⨅ i, (Ideal.span {πO}) ^ i := by
      rw [Submodule.mem_iInf]
      intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · exact sub_mem_span_pow τO πO q hτπ hqmem hpowmem h1 i hi x
    rw [hbot] at hmem
    exact sub_eq_zero.mp ((Submodule.mem_bot _).mp hmem)
  apply hτ
  refine AlgEquiv.ext fun y => ?_
  show τ y = y
  by_cases hy : valuation E y ≤ 1
  · have := congrArg Subtype.val (hall ⟨y, hy⟩)
    rw [hτO] at this
    exact this
  · have hy0 : y ≠ 0 := by
      rintro rfl
      exact hy (by rw [map_zero]; exact zero_le')
    have hy' : valuation E y⁻¹ ≤ 1 := ((Valuation.one_lt_val_iff _ hy0).mp (not_le.mp hy)).le
    have := congrArg Subtype.val (hall ⟨y⁻¹, hy'⟩)
    rw [hτO] at this
    simp only [map_inv₀] at this
    exact inv_injective this
end GlobalTheory.CompanionTheory.Unram
