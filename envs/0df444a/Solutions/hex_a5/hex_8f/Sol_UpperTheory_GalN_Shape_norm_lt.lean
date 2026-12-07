-- Prove2me | solution 1 for UpperTheory.GalN.Shape.norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:16:40.919379+00:00
-- url     : https://prove2.me/submissions/057a706d-cf50-48cc-b569-7aa359b55a67

import Definitions.hex_e0.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_ScalarOfCharpoly
import Definitions.hex_e7.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_OfTempered
import Definitions.hex_61.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNorm
import Definitions.hex_39.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSum
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_39.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedRestriction
import Definitions.hex_ce.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_MonodromyFreeOfEigenvalueRatio
import Theorems.hex_14.hex_be.Thm_UpperTheory_GalN_norm_le_of_tempered
import Theorems.hex_54.hex_8e.Thm_GlobalTheory_LocalInv_one_lt_normV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.GalN
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
namespace UpperTheory.GalN
namespace Shape
theorem _root_.solution {y : WD h} (hy : Shape y) {φ : Weil h} (hφ : deg φ = 1) {α : ℂ} (hα : α ∈ y.eig φ) :
    ‖α‖ < ((normV w : ℕ) : ℝ) ^ ((y.lpDim : ℝ) / 2) := by
  obtain ⟨t, s, β, ht, hs, hd, -, hβ, e⟩ := hy.eig hφ hα
  have hq : (1 : ℝ) < ((normV w : ℕ) : ℝ) := by exact_mod_cast one_lt_normV w
  have hd' : (t.lpDim : ℝ) ≤ y.lpDim := by exact_mod_cast hd
  rw [e]
  calc _ ≤ ((normV w : ℕ) : ℝ) ^ (((t.lpDim : ℝ) - 1) / 2) * ((normV w : ℕ) : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right (norm_le_of_tempered ht hφ hβ).2.1 (Real.rpow_nonneg (by linarith) _)
    _ < _ := by
        rw [← Real.rpow_add (by linarith)]
        exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith [(abs_lt.1 hs).2])
end Shape
end UpperTheory.GalN
