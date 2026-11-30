-- Prove2me | solution 1 for GlobalTheory.IwKInt.exists_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:10:25.526638+00:00
-- url     : https://prove2.me/submissions/23a97f12-644f-4dee-b3bb-362dbfececb9

import Mathlib
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwKInt
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
omit [LocallyCompactSpace G]
namespace GlobalTheory.IwKInt
theorem _root_.solution {Q K : Subgroup G} (hQ : IsClosed (Q : Set G)) (hK : IsCompact (K : Set G))
    (hQK : ∀ g, ∃ q ∈ Q, ∃ k ∈ K, g = q * k) (χ : Q →* ℝ≥0) (hχ : Continuous χ) :
    ∃ h : G → ℝ≥0, Continuous h ∧ (∀ x, h x ≠ 0) ∧ (∀ q : Q, ∀ x, h (q * x) = χ q * h x) ∧
      ∀ x, ∀ k ∈ K, h (x * k) = h x := by
  have hS : IsCompact (χ '' {q : Q | q.1 ∈ K}) := (hQ.isClosedEmbedding_subtypeVal.isCompact_preimage hK).image hχ
  obtain ⟨C, hC⟩ := hS.bddAbove
  have le1 : ∀ q : Q, q.1 ∈ K → χ q ≤ 1 := fun q hq => by
    by_contra h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (not_le.1 h)
    exact not_le.2 hk (by rw [← map_pow]; exact hC ⟨q ^ k, pow_mem hq k, rfl⟩)
  have triv : ∀ q : Q, q.1 ∈ K → χ q = 1 := fun q hq => by
    refine le_antisymm (le1 q hq) ?_
    have h1 := le1 q⁻¹ (inv_mem hq)
    calc (1 : ℝ≥0) = χ q * χ q⁻¹ := by rw [← map_mul, mul_inv_cancel, map_one]
      _ ≤ χ q * 1 := by gcongr
      _ = _ := mul_one _
  choose a ha b hb hab using hQK
  have key : ∀ (q : Q), ∀ k ∈ K, χ ⟨a (q * k), ha _⟩ = χ q := fun q k hk => by
    have e : (q⁻¹ * ⟨a (q * k), ha _⟩ : Q).1 = k * (b (q * k))⁻¹ := by
      have := hab (q * k)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← this, inv_mul_cancel_left]
    have h1 := triv _ (e ▸ mul_mem hk (inv_mem (hb _)))
    calc χ ⟨a (q * k), ha _⟩ = χ (q * (q⁻¹ * ⟨a (q * k), ha _⟩)) := by rw [mul_inv_cancel_left]
      _ = χ q := by rw [map_mul, h1, mul_one]
  refine ⟨fun x => χ ⟨a x, ha x⟩, ?_, fun x => ((Group.isUnit _).map χ).ne_zero, fun q x => ?_, fun x k hk => ?_⟩
  · refine continuous_iff_isClosed.2 fun Z hZ => ?_
    have e : (fun x => χ ⟨a x, ha x⟩) ⁻¹' Z = (Subtype.val '' (χ ⁻¹' Z)) * (K : Set G) := by
      ext x
      constructor
      · intro hx
        exact ⟨_, ⟨⟨a x, ha x⟩, hx, rfl⟩, b x, hb x, (hab x).symm⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, k, hk, rfl⟩
        show χ _ ∈ Z
        rw [key q k hk]; exact hq
    rw [e]
    exact (hQ.isClosedEmbedding_subtypeVal.isClosedMap _ (hZ.preimage hχ)).mul_right_of_isCompact hK
  · have := key (q * ⟨a x, ha x⟩) (b x) (hb x)
    rw [map_mul] at this
    have e : (q * ⟨a x, ha x⟩ : Q).1 * b x = q * x := by rw [Subgroup.coe_mul, mul_assoc, ← hab x]
    simp only [e] at this
    exact this
  · have := key ⟨a x, ha x⟩ (b x * k) (mul_mem (hb x) hk)
    have e : a x * (b x * k) = x * k := by rw [← mul_assoc, ← hab x]
    simp only [e] at this
    exact this
end GlobalTheory.IwKInt
