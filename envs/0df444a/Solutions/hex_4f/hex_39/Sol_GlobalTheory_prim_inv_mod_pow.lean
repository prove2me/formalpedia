-- Prove2me | solution 1 for GlobalTheory.prim_inv_mod_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:32:01.70702+00:00
-- url     : https://prove2.me/submissions/0c1e8e11-687e-4d95-81aa-4b54925a2ac1

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_59.hex_1e.Thm_GlobalTheory_PrimInv_core
import Theorems.hex_c5.hex_4d.Thm_GlobalTheory_T_valuationSubring_nonunits_pow_modEq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime]
    (A : ValuationSubring Ω), ((l : ℕ) : Ω) ∈ A.nonunits → ∀ (n L : ℕ) (P : HahnSeries ℚ Ω), 0 < L → Prim A P →
    (∀ r : ℚ, P.coeff r ≠ 0 → (r * L).den = 1) → ∃ Q : HahnSeries ℚ Ω, (∀ r, Q.coeff r ∈ A) ∧
    (∀ r : ℚ, Q.coeff r ≠ 0 → (r * L).den = 1) ∧ ∀ r, CgA A l n ((Q * P).coeff r) ((1 : HahnSeries ℚ Ω).coeff r) := by
  intro Ω _ _ _ l _ A hl n L P hL hP hPL
  have hnil : ∀ x ∈ A.nonunits, ∃ k : ℕ, ∃ z ∈ A, x ^ k = (l : Ω) * z := by
    intro x hx
    obtain ⟨k, z, hz, e⟩ := GlobalTheory.T.valuationSubring_nonunits_pow_modEq_zero l A hl x hx
    exact ⟨k, z, hz, by rw [sub_zero, pow_one] at e; exact e⟩
  have hPL' : PrimInv.LatS L P := by
    intro r hr
    exact ⟨(r * L).num, ((Rat.den_eq_one_iff _).1 (hPL r hr)).symm⟩
  obtain ⟨Q, hQI, hQL, hQD⟩ := PrimInv.core A (l : Ω) hnil L hL P hP hPL' n
  refine ⟨Q, hQI, fun r hr => ?_, fun r => ?_⟩
  · obtain ⟨k, hk⟩ := hQL r hr
    rw [hk]; simp
  · obtain ⟨z, hz, e⟩ := hQD r
    exact ⟨z, hz, by rw [← HahnSeries.coeff_sub, e]⟩
end GlobalTheory
