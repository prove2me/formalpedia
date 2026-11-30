-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AddBlock.mem_of_regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:52.803948+00:00
-- url     : https://prove2.me/submissions/19ed20a6-0f27-4c6b-9d4c-c505f6557a1b

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
import Theorems.hex_d9.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_mem_basicOpen_iff
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_exists_pow
import Theorems.hex_60.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_mem_regAt_gen
import Theorems.hex_3d.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_basicOpen_le_chartOpen
import Theorems.hex_3e.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_span_trace
import Theorems.hex_f7.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_exists_denom_of_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
variable {κ' : Type} (U : X.Opens) (hξ : genPt ξ ∈ U) (s : κ' → Ω) (i : κ')
variable {U hξ s i}
namespace GlobalTheory.CompanionTheory.Ar.AddBlock
theorem _root_.solution [Finite κ'] (hgen : IsCptGen ξ) (hU : IsAffineOpen U)
    (hcl : ∀ q ∈ U, genPt ξ ⤳ q) (hsi : s i ≠ 0) (hs : ∀ p : Cpt ξ, ∃ j, InChart ξ s j p)
    (B : Subring Ω) (hA : ∀ f, val ξ U hξ f ∈ B) (ht : ∀ j, s j / s i ∈ B) (a : Ω)
    (ha : ∀ p : Cpt ξ, p.1 ∈ chartOpen U hξ s i → a ∈ regAt ξ p) : a ∈ B := by
  let c : Ideal Γ(X, U) :=
    { carrier := {r | val ξ U hξ r * a ∈ B}
      add_mem' := fun {u v} hu hv => by
        change val ξ U hξ (u + v) * a ∈ B
        rw [map_add, add_mul]
        exact add_mem hu hv
      zero_mem' := by
        change val ξ U hξ 0 * a ∈ B
        simp
      smul_mem' := fun u v hv => by
        change val ξ U hξ (u * v) * a ∈ B
        rw [map_mul, _root_.mul_assoc]
        exact mul_mem (hA u) hv }
  have hrad : Ideal.span (trace U hξ s) ≤ c.radical := by
    rw [Ideal.span_le]
    intro f hf
    obtain ⟨b, j, hb, hv⟩ := exists_denom_of_trace (i := i) hsi hf
    by_cases hb0 : val ξ U hξ b = 0
    · refine ⟨1, ?_⟩
      change val ξ U hξ (f ^ 1) * a ∈ B
      rw [pow_one, hv, hb0]
      simp
    · have hbξ : genPt ξ ∈ X.basicOpen b := by
        refine (mem_basicOpen_iff hgen U hξ b ⟨genPt ξ, specializes_rfl⟩ hξ).2
          ⟨hb0, mem_regAt_gen hgen _ _, mem_regAt_gen hgen _ _⟩
      obtain ⟨N, e, he⟩ := exists_pow hgen hU hξ hcl b hbξ a
        fun p hp => ha p (basicOpen_le_chartOpen hb hp)
      refine ⟨N, ?_⟩
      change val ξ U hξ (f ^ N) * a ∈ B
      rw [map_pow, hv, mul_pow, mul_right_comm, he]
      exact mul_mem (hA e) (pow_mem (ht j) N)
  have htop : c.radical = ⊤ := by
    rw [eq_top_iff, ← span_trace (hξ := hξ) hU hcl hs]
    exact hrad
  have h1 : (1 : Γ(X, U)) ∈ c := by
    rw [Ideal.radical_eq_top.1 htop]
    trivial
  have h2 : val ξ U hξ 1 * a ∈ B := h1
  simpa using h2
end GlobalTheory.CompanionTheory.Ar.AddBlock
