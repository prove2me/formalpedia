-- Prove2me | solution 1 for GroundTheory.Global.mem_localInvDifferent_iff_valued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:06:39.599133+00:00
-- url     : https://prove2.me/submissions/48ab1bac-8a95-4e9b-a99b-79921d9850d8

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Theorems.hex_fa.hex_8d.Thm_GroundTheory_Global_intValuation_le_of_mem_ideal
import Theorems.hex_a3.hex_8d.Thm_GroundTheory_Global_exists_mem_ideal_intValuation_eq
import Theorems.hex_ef.hex_a4.Thm_GroundTheory_Global_valued_coe_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (z : v.adicCompletion K) :
    z ∈ localInvDifferent v ↔ Valued.v z ≤
      exp (FractionalIdeal.count K v ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K)) := by
  set δ := FractionalIdeal.count K v ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K)
  constructor
  · intro h
    obtain ⟨y, hy, hyv⟩ := exists_mem_ideal_intValuation_eq v (differentIdeal_ne_bot (A := ℤ))
    have h1 := h y hy
    rw [mem_adicCompletionIntegers, Valuation.map_mul, valued_coe_algebraMap, hyv] at h1
    calc Valued.v z = Valued.v z * exp (-δ) * exp δ := by
            rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ ≤ 1 * exp δ := by gcongr
      _ = exp δ := one_mul _
  · intro h y hy
    rw [mem_adicCompletionIntegers, Valuation.map_mul, valued_coe_algebraMap]
    calc Valued.v z * v.intValuation y ≤ exp δ * exp (-δ) :=
          mul_le_mul' h (intValuation_le_of_mem_ideal v (differentIdeal_ne_bot (A := ℤ)) hy)
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
end GroundTheory.Global
