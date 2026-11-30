-- Prove2me | solution 1 for P2M_GlobalTheory_K5_ZetaNonvanishing__valuation_sub_one_pow_sub_le_a42659ddd37b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:32:25.617439+00:00
-- url     : https://prove2.me/submissions/f2cb4bdf-d3d6-4e73-8f83-c37e89233c7d

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_30.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubOnePowEqPrimeStatement
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationTowerZetaSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.ZetaNonvanishing₂
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.K5.ZetaNonvanishing₂
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (v : Valuation Ω ℝ≥0) (x : Ω) (hx : v x ≤ 1) :
    v ((x - 1) ^ p - (x ^ p - 1)) ≤ v (p : Ω) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (⟨x, hx⟩ : v.integer) (-1)
  have hr' := congrArg Subtype.val hr
  push_cast at hr'
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [hodd.neg_one_pow] at hr'
  have e : (x - 1) ^ p - (x ^ p - 1) = (p : Ω) * (-(x * (r : Ω))) := by
    rw [sub_eq_add_neg x 1, hr']; ring
  rw [e, v.map_mul, v.map_neg, v.map_mul]
  have hr1 : v (r : Ω) ≤ 1 := r.2
  calc v (p : Ω) * (v x * v (r : Ω)) ≤ v (p : Ω) * (1 * 1) := by gcongr
    _ = v (p : Ω) := by simp
end GlobalTheory.K5.ZetaNonvanishing₂
