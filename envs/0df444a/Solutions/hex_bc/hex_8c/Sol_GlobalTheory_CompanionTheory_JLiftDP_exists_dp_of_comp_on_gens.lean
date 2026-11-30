-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JLiftDP.exists_dp_of_comp_on_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:37:24.419956+00:00
-- url     : https://prove2.me/submissions/0459b790-fdb4-4eb4-8a4b-834cb3210b36

import Mathlib
import Definitions.hex_b4.hex_7a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIdealLifts_NilpotentDividedPowerTrivial
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Definitions.hex_a9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowerEvalTwoVarsRingHom
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
import Theorems.hex_a6.hex_3f.Thm_GlobalTheory_CompanionTheory_JLiftDP_preDP_eval_zero
import Theorems.hex_0c.hex_ba.Thm_GlobalTheory_CompanionTheory_JLiftDP_preDP_comp_add
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PositivityTheory.JLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JLiftDP
open MvPolynomial Finset
namespace GlobalTheory.CompanionTheory.JLiftDP
theorem _root_.solution :
    ∀ (B : Type) [CommRing B] (J : Ideal B) (γ : ℕ → B → B) (s : Set B), IsPreDP J γ → J = Ideal.span s →
      (∀ x ∈ s, ∀ m n : ℕ, n ≠ 0 → γ m (γ n x) = (m.uniformBell n : B) * γ (m * n) x) →
      ∃ δ : DividedPowers J, δ.dpow = γ := by
  intro B _ J γ s h hJ hs
  have key : ∀ x ∈ J, ∀ m n : ℕ, n ≠ 0 → γ m (γ n x) = (m.uniformBell n : B) * γ (m * n) x := by
    intro x hx
    subst hJ
    induction hx using Submodule.span_induction with
    | mem x hxs => exact hs x hxs
    | zero =>
      intro m n hn
      rw [preDP_eval_zero h hn]
      by_cases hm : m = 0
      · subst hm
        rw [Nat.uniformBell_zero_left, zero_mul, h.zero 0 (Submodule.zero_mem _), Nat.cast_one, one_mul]
      · rw [preDP_eval_zero h hm, preDP_eval_zero h (mul_ne_zero hm hn), mul_zero]
    | add x y hx hy Px Py => exact fun m n hn ↦ preDP_comp_add h hx hy Px Py m n hn
    | smul a x hx Px =>
      intro m n hn
      rw [smul_eq_mul, h.mul n a x hx, h.mul m _ _ (h.mem n hn x hx), Px m n hn, h.mul (m * n) a x hx, ← pow_mul,
        mul_comm n m]
      ring
  exact ⟨{ dpow := γ
           dpow_null := fun hx ↦ h.null _ _ hx
           dpow_zero := fun hx ↦ h.zero _ hx
           dpow_one := fun hx ↦ h.one _ hx
           dpow_mem := fun hn hx ↦ h.mem _ hn _ hx
           dpow_add := fun hx hy ↦ h.add _ _ hx _ hy
           dpow_mul := fun hx ↦ h.mul _ _ _ hx
           mul_dpow := fun hx ↦ h.mul_dpow _ _ _ hx
           dpow_comp := fun hn hx ↦ key _ hx _ _ hn }, rfl⟩
end GlobalTheory.CompanionTheory.JLiftDP
