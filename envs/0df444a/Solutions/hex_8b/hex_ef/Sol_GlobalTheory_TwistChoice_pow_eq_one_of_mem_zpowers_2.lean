-- Prove2me | solution 2 for GlobalTheory.TwistChoice.pow_eq_one_of_mem_zpowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:27:53.626246+00:00
-- url     : https://prove2.me/submissions/bec667d7-b48b-4aef-aa08-34b3362ad0b6

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
namespace GlobalTheory.TwistChoice
theorem _root_.solution {R : Type} [CommRing R] {z x : Rˣ} {n : ℕ} (hz : IsPrimitiveRoot (z : R) n)
    (hx : x ∈ Subgroup.zpowers z) : x ^ n = 1 := by
  obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have h1 : z ^ n = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hz.pow_eq_one, Units.val_one])
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1, one_zpow]
end GlobalTheory.TwistChoice
