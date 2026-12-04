-- Prove2me | solution 1 for GlobalTheory.LevGChar.i_red_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:01:53.17063+00:00
-- url     : https://prove2.me/submissions/f05601b9-0e27-4f4d-a99d-327372565f37

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
import Theorems.hex_3f.hex_f8.Thm_GlobalTheory_LevGChar_isUnit_int
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.LevGChar
theorem _root_.solution {p : ℕ} [Fact p.Prime] (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)))
    (red : ↥(v.adicCompletionIntegers (maximalRealSubfield L)) →+* ZMod p) (z : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : Valued.v (z : v.adicCompletion (maximalRealSubfield L)) < 1 → red z = 0 := by
  intro hz
  by_contra hne
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, red z * c = 1 := ⟨(red z)⁻¹, mul_inv_cancel₀ hne⟩
  have h1 : Valued.v ((((c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) * z : ↥(v.adicCompletionIntegers (maximalRealSubfield L)))) : v.adicCompletion (maximalRealSubfield L)) < 1 := by
    have hle : Valued.v (((c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))).2
    rw [show ((((c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) * z : ↥(v.adicCompletionIntegers (maximalRealSubfield L)))) : v.adicCompletion (maximalRealSubfield L)) = ((c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : v.adicCompletion (maximalRealSubfield L)) * (z : v.adicCompletion (maximalRealSubfield L)) from rfl, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hle) hz
  have hw : Valued.v (((1 - (c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) * z : ↥(v.adicCompletionIntegers (maximalRealSubfield L)))) : v.adicCompletion (maximalRealSubfield L)) = 1 := by
    rw [show (((1 - (c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) * z : ↥(v.adicCompletionIntegers (maximalRealSubfield L)))) : v.adicCompletion (maximalRealSubfield L)) = 1 + -((((c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) * z : ↥(v.adicCompletionIntegers (maximalRealSubfield L)))) : v.adicCompletion (maximalRealSubfield L)) by
      push_cast; ring]
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, map_one]; exact h1), map_one]
  have hu : IsUnit (1 - (c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) * z) := isUnit_int hw (1 - (c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) * z).2
  have h0 : red (1 - (c.val : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) * z) = 0 := by
    rw [map_sub, map_one, map_mul, map_natCast, ZMod.natCast_zmod_val, mul_comm, hc, sub_self]
  exact not_isUnit_zero (h0 ▸ hu.map red)
end GlobalTheory.LevGChar
