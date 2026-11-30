-- Prove2me | solution 1 for GlobalTheory.ZJ.sub_const_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:55:14.797432+00:00
-- url     : https://prove2.me/submissions/5367c82b-24bf-47d7-a63d-548dd0abf349

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ
namespace GlobalTheory.ZJ
theorem _root_.solution {S L k : Type} [CommRing S] [IsLocalRing S] [CommRing L] [_root_.IsReduced L]
    [Field k] (hk : ∀ x : k, x ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1)
    (κ : k →+* L) (ε : L →+* k) (hεκ : ∀ x, ε (κ x) = x) (hu : ∀ x, ε x ≠ 0 → IsUnit x)
    (ψ : S →+* L) {g : ℕ} (v : Fin g → S) (J : Ideal S) (hJ : ∀ x ∈ J, ψ x = 0)
    (hm : IsLocalRing.maximalIdeal S = Ideal.span (Set.range v) ⊔ J.radical) (a : S) :
    ψ a - κ (ε (ψ a)) ∈ Ideal.span (Set.range fun i => ψ (v i)) := by
  have h0 : ∀ b : S, ε (ψ b) = 0 → ψ b ∈ Ideal.span (Set.range fun i => ψ (v i)) := by
    intro b hb
    have hbm : b ∈ IsLocalRing.maximalIdeal S := by
      intro hub
      exact ((hub.map ψ).map ε).ne_zero hb
    have hle : IsLocalRing.maximalIdeal S ≤ (Ideal.span (Set.range fun i => ψ (v i))).comap ψ := by
      rw [hm]
      refine sup_le (Ideal.span_le.2 ?_) ?_
      · rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨i, rfl⟩
      · rintro x ⟨n, hn⟩
        have : IsNilpotent (ψ x) := ⟨n, by rw [← map_pow]; exact hJ _ hn⟩
        rw [Ideal.mem_comap, this.eq_zero]
        exact Ideal.zero_mem _
    exact hle hbm
  by_cases ha : ε (ψ a) = 0
  · rw [ha, map_zero, sub_zero]
    exact h0 a ha
  obtain ⟨n, hn, hn'⟩ := hk _ ha
  have hfin : IsOfFinOrder (ε (ψ a)) := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hn'⟩
  have hpos := hfin.orderOf_pos
  have hprim := IsPrimitiveRoot.orderOf (ε (ψ a))
  have h1 := pow_orderOf_eq_one (ε (ψ a))
  generalize orderOf (ε (ψ a)) = m at hpos hprim h1
  have : NeZero m := ⟨hpos.ne'⟩
  have hm0 : (m : k) ≠ 0 := hprim.neZero'.ne
  have h2 := h0 (a ^ m - 1) (by simp [h1])
  have h3 := Commute.mul_geom_sum₂ (Commute.all (ψ a) (κ (ε (ψ a)))) m
  have h4 : IsUnit (∑ i ∈ Finset.range m, ψ a ^ i * κ (ε (ψ a)) ^ (m - 1 - i)) := by
    apply hu
    simp only [map_sum, map_mul, map_pow, hεκ]
    rw [geom_sum₂_self]
    exact mul_ne_zero hm0 (pow_ne_zero _ ha)
  rw [← Ideal.mul_unit_mem_iff_mem _ h4, h3, ← map_pow κ, h1]
  simpa using h2
end GlobalTheory.ZJ
