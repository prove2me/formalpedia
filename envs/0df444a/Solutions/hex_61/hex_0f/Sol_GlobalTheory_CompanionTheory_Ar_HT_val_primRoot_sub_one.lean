-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.val_primRoot_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:05:03.651408+00:00
-- url     : https://prove2.me/submissions/cbb8f8a6-2fa2-4738-b290-917774e06b67

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_4f.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PrimRootSubOnePowAssociated
import Theorems.hex_32.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_HT_primRoot_sub_one_pow_associated
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
namespace GlobalTheory.CompanionTheory.Ar.HT
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O) (p : ℕ) [Fact p.Prime] (ζ : O), IsPrimitiveRoot (algebraMap O C ζ) p → v (p : C) < 1 → v (algebraMap O C (ζ - 1)) ^ (p - 1) = v (p : C) ∧ (ζ - 1) ∣ (p : O) ∧ algebraMap O C (ζ - 1) ≠ 0 ∧ (v (p : C) = (p : NNReal)⁻¹ → -Real.log (v (algebraMap O C (ζ - 1))) = Real.log p / ((p : ℝ) - 1)) := by
  intro C _ v O _ _ hv p hp ζ hζ _
  have hp := hp.out
  have h2 := hp.two_le
  have : IsDomain O := hv.hom_inj.isDomain (algebraMap O C)
  have hζO : IsPrimitiveRoot ζ p := hζ.of_map_of_injective hv.hom_inj
  have ha := primRoot_sub_one_pow_associated hp hζO
  have h1 : v (algebraMap O C (ζ - 1)) ^ (p - 1) = v (p : C) := by
    obtain ⟨u, hu⟩ := ha
    have := congrArg (fun x => v (algebraMap O C x)) hu
    simp only [map_mul, map_pow, map_natCast, hv.one_of_isUnit u.isUnit, mul_one] at this
    exact this
  refine ⟨h1, (dvd_pow_self _ (by omega)).trans ha.dvd, ?_, fun hvp => ?_⟩
  · rw [map_sub, map_one, sub_ne_zero]
    exact hζ.ne_one hp.one_lt
  · rw [hvp] at h1
    have h3 := congrArg (fun x : NNReal => Real.log (x : ℝ)) h1
    simp only [NNReal.coe_pow, Real.log_pow, NNReal.coe_inv, Real.log_inv, NNReal.coe_natCast] at h3
    rw [Nat.cast_sub hp.one_le, Nat.cast_one] at h3
    have h4 : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast h2
      linarith [this] |> fun (h : (0:ℝ) < (p:ℝ) - 1) => h.ne'
    rw [eq_div_iff h4]
    linarith
end GlobalTheory.CompanionTheory.Ar.HT
