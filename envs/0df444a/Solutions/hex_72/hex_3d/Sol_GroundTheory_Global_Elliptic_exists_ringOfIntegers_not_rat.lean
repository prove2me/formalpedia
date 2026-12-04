-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_ringOfIntegers_not_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:32:33.048401+00:00
-- url     : https://prove2.me/submissions/9c661275-9d88-469d-beea-34cd2d5e62a9

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution : ∃ θ : 𝓞 K, ∀ q : ℚ, algebraMap ℚ K q ≠ algebraMap (𝓞 K) K θ := by
  by_contra hall
  push_neg at hall
  have hsurj : ∀ x : K, ∃ q : ℚ, algebraMap ℚ K q = x := by
    intro x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    obtain ⟨qa, ha⟩ := hall a
    obtain ⟨qb, hb⟩ := hall b
    exact ⟨qa / qb, by rw [map_div₀, ha, hb]⟩
  have htop : (⊥ : Subalgebra ℚ K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨q, rfl⟩ := hsurj x
    exact Subalgebra.algebraMap_mem _ q
  have := Subalgebra.bot_eq_top_iff_finrank_eq_one.mp htop
  omega
end GroundTheory.Global.Elliptic
