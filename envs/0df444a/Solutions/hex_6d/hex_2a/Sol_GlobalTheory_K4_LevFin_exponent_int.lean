-- Prove2me | solution 1 for GlobalTheory.K4.LevFin.exponent_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:23:21.149451+00:00
-- url     : https://prove2.me/submissions/1d105544-5e20-4261-a7c7-1f1d4b0cd52a

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientIntegralHolomorphic
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnits
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionSlTwoIntInvariantStatement
import Definitions.hex_67.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionTendstoConstTermExponentialStatement
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfSlTwoIntInvariantBoundedUpperHalfPlaneStatement
import Definitions.hex_5a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesPowOfLeadingQInvStatement
import Definitions.hex_41.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalFixedFieldMapOfFiniteIndexStatement
import Definitions.hex_0b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLev
import Theorems.hex_c5.hex_6c.Thm_GlobalTheory_K4_LevFin_exists_im_gt
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_69.hex_eb.Thm_GlobalTheory_KExp_uniq
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_4b.hex_1c.Thm_GlobalTheory_QFam_HasQ_sub
import Theorems.hex_d2.hex_9a.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory.KZ
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.LevFin
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.K4.LevFin
theorem _root_.solution (X : Tower Ω ε) (h : X.K) (hT : X.sl (ofSL ModularGroup.T) h = h) (r : ℚ)
    (hr : (X.exp h).coeff r ≠ 0) : ∃ m : ℤ, r = m := by
  obtain ⟨φ, C, hφ, hsum⟩ := X.an_exp h
  have hmob : ∀ z : ℂ, mob (ofSL ModularGroup.T) z = z + 1 := by
    intro z
    have he : ∀ i j, ent (ofSL ModularGroup.T) i j = ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) :=
      fun _ _ => rfl
    simp [mob, he, ModularGroup.coe_T]
  have h1 := X.an_sl (ofSL ModularGroup.T) h φ hφ
  rw [hT, hφ] at h1
  simp only [hmob] at h1
  have hev : {z : ℂ | φ z = φ (z + 1)} ∈ Filter.codiscreteWithin Hs := Filter.Germ.coe_eq.mp h1
  let d : ℚ → ℂ := fun r => ε ((X.exp h).coeff r) * (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) - 1)
  have hs : ∀ z : ℂ, C < z.im →
      HasSum (fun r : ℚ => d r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z)) (φ (z + 1) - φ z) := by
    intro z hz
    have := (hsum (z + 1) (by simpa using hz)).sub (hsum z hz)
    have e : (fun r : ℚ => d r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z)) = fun r : ℚ =>
        ε ((X.exp h).coeff r) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (z + 1)) -
          ε ((X.exp h).coeff r) * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z) := by
      funext r
      simp only [d]
      rw [mul_add, mul_one, Complex.exp_add]
      ring
    rw [e]
    exact this
  have hd : d = 0 := by
    refine GlobalTheory.KExp.uniq d ?_ {z | C < z.im ∧ φ z = φ (z + 1)} ?_ (Complex.I * (|C| + 1)) ?_ ?_
    · refine (X.exp h).isWF_support.mono ?_
      intro r hr
      by_contra hn
      apply hr
      have : (X.exp h).coeff r = 0 := by simpa [HahnSeries.support] using hn
      simp [d, this]
    · intro z hz
      have := hs z hz.1
      rwa [← hz.2, sub_self] at this
    · refine (hs _ ?_).summable
      simp; have := le_abs_self C; linarith
    · intro y
      obtain ⟨z, hz, hy⟩ := exists_im_gt hev (max y C)
      exact ⟨z, ⟨lt_of_le_of_lt (le_max_right _ _) hy, hz⟩, lt_of_le_of_lt (le_max_left _ _) hy⟩
  have h2 := congrFun hd r
  simp only [d, Pi.zero_apply, mul_eq_zero, map_eq_zero, hr, false_or, sub_eq_zero] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h2
  refine ⟨n, ?_⟩
  have h3 : (r : ℂ) = n := by
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    apply mul_left_cancel₀ hne
    rw [hn]; ring
  exact_mod_cast h3
end GlobalTheory.K4.LevFin
