-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ExtraBlocks.exists_unit_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:26:50.722724+00:00
-- url     : https://prove2.me/submissions/81bc18de-bc57-42c9-b6f2-9bbf4b2224bf

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_cd.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeChartSpanStatement
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
import Definitions.hex_14.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundles
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExtraBlocks
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.ExtraBlocks
theorem _root_.solution {B : Type} [Fintype B] (A : Subring Ω) [IsLocalRing A] (z : B → Ω) {f : Ω} (hf : f ≠ 0)
    (h : Submodule.span A (Set.range z) = Submodule.span A {f}) :
    ∃ l, z l ≠ 0 ∧ ∀ l', z l' / z l ∈ A := by
  classical
  have hz : ∀ i, ∃ a : A, (a : Ω) * f = z i := fun i => by
    have hi : z i ∈ Submodule.span A {f} := h ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hi
    exact ⟨a, ha⟩
  choose a ha using hz
  have hf' : f ∈ Submodule.span A (Set.range z) := h ▸ Submodule.mem_span_singleton_self f
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hf'
  have hsum : ∑ i, c i * a i = 1 := by
    have h1 : (∑ i, (c i : Ω) * a i) * f = 1 * f := by
      rw [Finset.sum_mul, _root_.one_mul]
      conv_rhs => rw [← hc]
      exact Finset.sum_congr rfl fun i _ => by rw [_root_.mul_assoc, ha]; rfl
    have h2 := mul_right_cancel₀ hf h1
    exact Subtype.ext (by simpa using h2)
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (a l) := by
    by_contra hn
    push_neg at hn
    have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [← hsum]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 (hn i))
    exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal A).ne_top h1
  obtain ⟨b, hb⟩ := hl.exists_right_inv
  have hb' : (a l : Ω) * b = 1 := by simpa using congrArg (Subtype.val) hb
  have ha0 : (a l : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one hb'
  refine ⟨l, by rw [← ha]; exact mul_ne_zero ha0 hf, fun l' => ?_⟩
  have e : z l' / z l = ((a l' * b : A) : Ω) := by
    rw [← ha, ← ha, mul_div_mul_right _ _ hf]
    push_cast
    field_simp
    have : (b : Ω) = (a l : Ω)⁻¹ := eq_inv_of_mul_eq_one_right hb'
    rw [this]
    field_simp
  rw [e]
  exact (a l' * b).2
end GlobalTheory.CompanionTheory.Ar.ExtraBlocks
