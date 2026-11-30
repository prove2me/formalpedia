-- Prove2me | solution 1 for GlobalTheory.MomCrit.Bp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:03.529412+00:00
-- url     : https://prove2.me/submissions/3e0dfa7e-56ff-4d55-a9af-7d0b2b9d8e1f

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomCrit
theorem _root_.solution {κ : Type} [Fintype κ] (n : κ → ℕ) : Bp n = (∏ i, ((n i).factorial : ℂ)) • Bm n := by
  rw [Bm, Bp, Finset.prod_mul_distrib, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_prod, ← map_mul,
    ← Finset.prod_mul_distrib]
  have : ∀ i, ((n i).factorial : ℂ) * ((n i).factorial : ℂ)⁻¹ = 1 := fun i =>
    mul_inv_cancel₀ (by exact_mod_cast (n i).factorial_ne_zero)
  simp [this]
end GlobalTheory.MomCrit
