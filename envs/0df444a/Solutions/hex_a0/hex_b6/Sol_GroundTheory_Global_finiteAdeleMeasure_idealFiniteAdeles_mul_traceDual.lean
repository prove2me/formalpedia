-- Prove2me | solution 1 for GroundTheory.Global.finiteAdeleMeasure_idealFiniteAdeles_mul_traceDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:07:55.982715+00:00
-- url     : https://prove2.me/submissions/cf6d9036-5747-49d6-972e-7dff1599b652

import Mathlib
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Theorems.hex_36.hex_fa.Thm_GroundTheory_Global_finiteAdeleMeasure_idealFiniteAdeles_toReal
import Theorems.hex_a6.hex_ab.Thm_GroundTheory_Global_traceDualIdeal_eq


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
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (finiteAdeleMeasure K (idealFiniteAdeles I)).toReal *
      (finiteAdeleMeasure K (idealFiniteAdeles (traceDualIdeal K I))).toReal = 1 := by
  rw [finiteAdeleMeasure_idealFiniteAdeles_toReal, finiteAdeleMeasure_idealFiniteAdeles_toReal,
    traceDualIdeal_eq, map_inv₀, map_mul, FractionalIdeal.coeIdeal_absNorm,
    absNorm_differentIdeal K (𝓞 K)]
  have hN : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero)
  have hs : ((NNReal.sqrt ‖discr K‖₊ : ℝ)) ^ 2 = ((discr K).natAbs : ℝ) := by
    rw [← NNReal.coe_pow, NNReal.sq_sqrt, coe_nnnorm, Int.norm_eq_abs, Nat.cast_natAbs,
      Int.cast_abs]
  have hs0 : (NNReal.sqrt ‖discr K‖₊ : ℝ) ≠ 0 := by
    exact_mod_cast sqrt_discr_ne_zero K
  generalize (NNReal.sqrt ‖discr K‖₊ : ℝ) = s at hs hs0 ⊢
  generalize (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) = N at hN ⊢
  rw [Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast, ← hs]
  field_simp
end GroundTheory.Global
