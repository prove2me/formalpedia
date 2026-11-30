-- Prove2me | solution 1 for GlobalTheory.K4.LevFin.hol_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:23:25.520807+00:00
-- url     : https://prove2.me/submissions/f694d257-c05a-4007-be3a-5317463328b0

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
import Theorems.hex_74.hex_63.Thm_GlobalTheory_K4_LevFin_hol_of_mem_adjoin
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_27.hex_17.Thm_GlobalTheory_KZ_SiegelModel_germ_eq_of_eqOn
import Theorems.hex_e5.hex_ec.Thm_GlobalTheory_KZ_SiegelModel_isOpen_Hs
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_QFam_HasQ_add
import Theorems.hex_9a.hex_eb.Thm_GlobalTheory_SiegQ_Good_pow
import Theorems.hex_83.hex_1e.Thm_GlobalTheory_quotient_integral_holomorphic
import Theorems.hex_d7.hex_fc.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_add
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_b5.hex_6e.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_pow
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
theorem _root_.solution (X : Tower Ω ε) (y : X.K) (hy : IsIntegral (Algebra.adjoin Ω {X.jK}) y) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an y = (φ : Mero) := by
  have hcongr := @SiegelModel.germ_eq_of_eqOn
  have hid := GlobalTheory.FN.germ_main.2.1
  have hunit := GlobalTheory.FN.germ_main.2.2
  obtain ⟨P, hPm, hP⟩ := hy
  set n := P.natDegree with hn
  choose r hrd hran using fun i : Fin n => hol_of_mem_adjoin X _ (P.coeff i).2
  have heq : X.an y ^ n + ∑ i : Fin n, ((r i : ℂ → ℂ) : Mero) * X.an y ^ (i : ℕ) = 0 := by
    have h0 := congrArg X.an hP
    rw [hPm.as_sum] at h0
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finset_sum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, map_add, map_pow, map_sum, map_mul, map_zero] at h0
    rw [← hn, Finset.sum_range (fun i => X.an (algebraMap _ X.K (P.coeff i)) * X.an y ^ i)] at h0
    rw [← h0]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hran i]; rfl
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := X.an_mero y
  have hbz : ∃ z ∈ Hs, b z ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hb0
    have := hcongr (φ := b) (ψ := fun _ => 0) hc
    rw [this]; rfl
  have hF : ((fun z => a z ^ n + ∑ i : Fin n, r i z * a z ^ (i : ℕ) * b z ^ (n - i) : ℂ → ℂ) : Mero) = 0 := by
    have e1 : (fun z => a z ^ n + ∑ i : Fin n, r i z * a z ^ (i : ℕ) * b z ^ (n - i) : ℂ → ℂ) =
        a ^ n + ∑ i : Fin n, r i * a ^ (i : ℕ) * b ^ (n - i) := by
      funext z; simp [Finset.sum_apply]
    rw [e1]
    have e2 : ((a ^ n + ∑ i : Fin n, r i * a ^ (i : ℕ) * b ^ (n - i) : ℂ → ℂ) : Mero) =
        (a : Mero) ^ n + ∑ i : Fin n, ((r i : ℂ → ℂ) : Mero) * (a : Mero) ^ (i : ℕ) * (b : Mero) ^ (n - i) := by
      have := map_add (Filter.Germ.coeRingHom (R := ℂ) (Filter.codiscreteWithin Hs)) (a ^ n)
        (∑ i : Fin n, r i * a ^ (i : ℕ) * b ^ (n - i))
      simp only [map_sum, map_mul, map_pow] at this
      exact this
    rw [e2, ← hab]
    calc (X.an y * (b : Mero)) ^ n + ∑ i : Fin n, ((r i : ℂ → ℂ) : Mero) * (X.an y * (b : Mero)) ^ (i : ℕ) *
          (b : Mero) ^ (n - i)
        = (b : Mero) ^ n * (X.an y ^ n + ∑ i : Fin n, ((r i : ℂ → ℂ) : Mero) * X.an y ^ (i : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow, mul_comm ((b : Mero) ^ n)]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hi : (i : ℕ) ≤ n := i.2.le
          rw [mul_pow, ← pow_mul_pow_sub (b : Mero) hi]
          ring
      _ = 0 := by rw [heq, mul_zero]
  have hFd : DifferentiableOn ℂ (fun z => a z ^ n + ∑ i : Fin n, r i z * a z ^ (i : ℕ) * b z ^ (n - i)) Hs := by
    refine (ha.pow n).add (DifferentiableOn.fun_sum (fun i _ => ((hrd i).mul (ha.pow _)).mul (hb.pow _)))
  have hFz : ∀ z ∈ Hs, a z ^ n + ∑ i : Fin n, r i z * a z ^ (i : ℕ) * b z ^ (n - i) = 0 := by
    intro z hz
    exact hid _ (fun _ => (0 : ℂ)) hFd (differentiableOn_const 0) (by rw [hF]; rfl) z hz
  obtain ⟨h0, hh0, hah0, -⟩ := GlobalTheory.quotient_integral_holomorphic Hs n a b r GlobalTheory.FN.isOpen_Hs
    GlobalTheory.FN.isPreconnected_Hs ha hb hrd hbz hFz
  have hbu : IsUnit (b : Mero) := (hunit b hb hb0).2
  refine ⟨h0, hh0, ?_⟩
  have e : (a : Mero) = ((h0 : ℂ → ℂ) : Mero) * (b : Mero) := by
    rw [hcongr (φ := a) (ψ := h0 * b) hah0]; rfl
  rw [e] at hab
  exact hbu.mul_right_cancel hab
end GlobalTheory.K4.LevFin
