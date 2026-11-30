-- Prove2me | solution 1 for GlobalTheory.KZ.ExpBound.bound_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:32.727943+00:00
-- url     : https://prove2.me/submissions/06e2f249-cecd-4dcf-b6e9-450e8910a5ee

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_d5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionTendstoConstTermExponential
import Theorems.hex_12.hex_3d.Thm_GlobalTheory_KZ_ExpBound_series_bound
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_e5.hex_ec.Thm_GlobalTheory_KZ_SiegelModel_isOpen_Hs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ExpBound
namespace GlobalTheory.KZ.ExpBound
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (h : X.K) (φ : ℂ → ℂ), ContinuousOn φ Hs → X.an h = (φ : Mero) → (∀ r : ℚ, (X.exp h).coeff r ≠ 0 → ∃ n : ℕ, r = n) → ∃ B t : ℝ, ∀ z ∈ Hs, t < z.im → ‖φ z - ε ((X.exp h).coeff 0)‖ ≤ B * Real.exp (-(2 * Real.pi * (z.im - t))) := by
  intro Ω _ _ ε X h φ hφc hφ hsupp
  obtain ⟨φ', C, hφ', hsum⟩ := X.an_exp h
  have hsumN : ∀ z : ℂ, C < z.im → HasSum (fun n : ℕ => ε ((X.exp h).coeff (n : ℚ)) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) (φ' z) := by
    intro z hz
    have h1 := hsum z hz
    rw [← (Nat.cast_injective (R := ℚ)).hasSum_iff] at h1
    · simpa [Function.comp_def] using h1
    · intro r hr
      have : (X.exp h).coeff r = 0 := by
        by_contra hne
        obtain ⟨n, rfl⟩ := hsupp r hne
        exact hr ⟨n, rfl⟩
      simp [this]
  obtain ⟨B, t, hB⟩ := series_bound (fun n : ℕ => ε ((X.exp h).coeff (n : ℚ))) φ' C hsumN
  simp only [Nat.cast_zero] at hB
  refine ⟨B, t, fun z hz htz => ?_⟩
  have hev : φ =ᶠ[Filter.codiscreteWithin Hs] φ' := Filter.Germ.coe_eq.mp (hφ.symm.trans hφ')
  have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hev z hz
  have hHs : Hs ∈ nhds z := SiegelModel.isOpen_Hs.mem_nhds hz
  have h2 : Hs ∈ nhdsWithin z {z}ᶜ := mem_nhdsWithin_of_mem_nhds hHs
  have h3 : {w : ℂ | t < w.im} ∈ nhdsWithin z {z}ᶜ :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds htz)
  have hl : Filter.Tendsto (fun w => ‖φ w - ε ((X.exp h).coeff 0)‖) (nhdsWithin z {z}ᶜ)
      (nhds ‖φ z - ε ((X.exp h).coeff 0)‖) :=
    (((hφc.continuousAt hHs).sub continuousAt_const).norm.tendsto).mono_left nhdsWithin_le_nhds
  have hc : Continuous fun w : ℂ => B * Real.exp (-(2 * Real.pi * (w.im - t))) := by fun_prop
  refine le_of_tendsto_of_tendsto hl ((hc.tendsto z).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
  rcases hw1 with e | e
  · have e' : φ w = φ' w := e
    rw [e']
    exact hB w hw3
  · exact absurd hw2 e
end GlobalTheory.KZ.ExpBound
