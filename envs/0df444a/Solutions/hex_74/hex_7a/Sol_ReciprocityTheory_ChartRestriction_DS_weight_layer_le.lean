-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.weight_layer_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:11:08.2893+00:00
-- url     : https://prove2.me/submissions/7307a532-34cc-494c-8c85-2dd08acbef13

import Definitions.hex_64.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_LayerSpan
import Definitions.hex_e5.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_Numerics
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_2d.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_WeightBound
import Theorems.hex_a8.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_sqrt_nsq_add_ncSum_le
import Theorems.hex_f2.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E) (hVf : FiniteDimensional ℂ V)
    (hVK : IsKStableSub ε E V) {R : ℝ}
    (hR : ∀ v ∈ V, v ≠ 0 → ∀ ν : Fin n → ℝ, (∀ a, E a a v = (ν a : ℂ) • v) →
      √(nsq (ν + rhoC ε)) ≤ R)
    (k : ℕ) {w : M} (hw : w ∈ layer ε E V k) (hw0 : w ≠ 0) {μ : Fin n → ℝ}
    (hμ : ∀ a, E a a w = (μ a : ℂ) • w) :
    √(nsq (μ + rhoC ε)) ≤ R + √2 * k := by
  classical
  have hspan := layer_le_span hE hU hVf hVK k hw
  by_contra hcon
  have hP : ∀ s ∈ layerWtVecs ε E V k, (∀ a, ∃ l : ℂ, E a a s = l • s) ∧
      (s = 0 ∨ ∃ a, ∃ l : ℝ, l ≠ μ a ∧ E a a s = (l : ℂ) • s) := by
    intro s hs
    obtain ⟨ν, ω, j, hj, hω, ⟨v, hv, hv0, hνv⟩, hs'⟩ := hs
    refine ⟨fun a => ⟨_, hs' a⟩, ?_⟩
    by_cases hl : ν + ω = μ
    · exfalso
      subst hl
      apply hcon
      rw [add_right_comm]
      calc √(nsq (ν + rhoC ε + ω)) ≤ √(nsq (ν + rhoC ε)) + √2 * j := sqrt_nsq_add_ncSum_le hω _
        _ ≤ R + √2 * k := add_le_add (hR v hv hv0 ν hνv)
            (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hj) (Real.sqrt_nonneg 2))
    · right
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hl
      exact ⟨a, (ν + ω) a, ha, hs' a⟩
  have key : ∀ G : Finset M, (∀ s ∈ G, (∀ a, ∃ l : ℂ, E a a s = l • s) ∧
      (s = 0 ∨ ∃ a, ∃ l : ℝ, l ≠ μ a ∧ E a a s = (l : ℂ) • s)) →
      ∃ T : Module.End ℂ M, ∃ c : ℂ, c ≠ 0 ∧ T w = c • w ∧ ∀ s ∈ G, T s = 0 := by
    intro G
    refine Finset.induction_on G ?_ ?_
    · intro _
      exact ⟨1, 1, one_ne_zero, by simp, by simp⟩
    · intro s G hsG ih hG
      obtain ⟨T, c, hc, hTw, hTG⟩ := ih fun x hx => hG x (Finset.mem_insert_of_mem hx)
      rcases (hG s (Finset.mem_insert_self s G)).2 with h0 | ⟨a, l, hl, hs⟩
      · refine ⟨T, c, hc, hTw, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [h0, map_zero]
        · exact hTG x hx
      · refine ⟨T * (E a a - (l : ℂ) • 1), c * ((μ a : ℂ) - l),
          mul_ne_zero hc (sub_ne_zero.2 (by exact_mod_cast hl.symm)), ?_, ?_⟩
        · have h1 : (T * (E a a - (l : ℂ) • 1)) w = T (((μ a : ℂ) - l) • w) := by
            simp [hμ a, sub_smul]
          rw [h1, map_smul, hTw, smul_smul, mul_comm]
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [hs]
          · obtain ⟨l', hx'⟩ := (hG x (Finset.mem_insert_of_mem hx)).1 a
            have h2 : (T * (E a a - (l : ℂ) • 1)) x = T ((l' - l) • x) := by
              simp [hx', sub_smul]
            rw [h2, map_smul, hTG x hx, smul_zero]
  obtain ⟨F, hFS, hwF⟩ := Submodule.mem_span_finite_of_mem_span hspan
  obtain ⟨T, c, hc, hTw, hTF⟩ := key F fun s hs => hP s (hFS hs)
  have hle : Submodule.span ℂ (F : Set M) ≤ LinearMap.ker T :=
    Submodule.span_le.2 fun s hs => LinearMap.mem_ker.2 (hTF s hs)
  have h0 : T w = 0 := LinearMap.mem_ker.1 (hle hwF)
  rw [hTw] at h0
  exact hw0 ((smul_eq_zero.1 h0).resolve_left hc)
end ReciprocityTheory.ChartRestriction.DS
