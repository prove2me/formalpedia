-- Prove2me | solution 1 for GlobalTheory.SquareIso.local_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:48:28.44212+00:00
-- url     : https://prove2.me/submissions/9f2fa5cc-b583-4e67-b784-ae360381f532

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
import Theorems.hex_aa.hex_d0.Thm_GlobalTheory_SquareIso_thetaFac_ne_zero
import Theorems.hex_45.hex_c0.Thm_GlobalTheory_SquareIso_thetaFac_mulN
import Theorems.hex_d9.hex_4f.Thm_GlobalTheory_SquareIso_iso_trans
import Theorems.hex_77.hex_41.Thm_GlobalTheory_SquareIso_iso_symm
import Theorems.hex_03.hex_7e.Thm_GlobalTheory_SquareIso_iso_pow
import Theorems.hex_6a.hex_c1.Thm_GlobalTheory_SquareIso_iso_mulPull
import Theorems.hex_6f.hex_21.Thm_GlobalTheory_SquareIso_char_zsmul
import Theorems.hex_1a.hex_0f.Thm_GlobalTheory_FlatKernel_flatL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FlatKernel.flatL_apply



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.SquareIso
theorem _root_.solution {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (n : ℤ)
    {j : Fl g → Pt E g → ℂ} {χ : Fl g → E → ℂ}
    (hχ0 : ∀ l ∈ stdLat g, ∀ b ∈ U, χ l b ≠ 0)
    (hχ : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b ∈ U, χ (l + l') b = χ l b * χ l' b)
    {φ₀ ι : Pt E g → ℂ}
    (h₀ : IsBundleIso U τ (stdLat g) j (fun l P => thetaFac τ l P * χ l P.1) φ₀)
    (hι : IsBundleIso U τ (stdLat g) (mulPullFactor (-1) j) j ι) :
    ∃ φ, IsBundleIso U τ (stdLat g) (mulPullFactor n j)
      (fun l P => j l P ^ (n.natAbs ^ 2)) φ := by
  set K : Fl g → Pt E g → ℂ := fun l P => thetaFac τ l P * χ l P.1 with hK
  have hpullK : ∀ m : ℤ, ∀ l ∈ stdLat g, ∀ P ∈ cov U g,
      mulPullFactor m K l P = thetaFac τ l P ^ (m.natAbs ^ 2) * χ l P.1 ^ m := by
    intro m l hl P hP
    simp only [hK, mulPullFactor, thetaFac_mulN]
    rw [show (mulN m P).1 = P.1 from rfl, char_zsmul hχ0 hχ hl hP.1]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, IsBundleIso U τ (stdLat g) (mulPullFactor (-1) K) K ψ :=
    ⟨_, iso_trans (iso_trans (iso_symm (iso_mulPull (-1) h₀)) hι) h₀⟩
  have hψe : ∀ l ∈ stdLat g, ∀ P ∈ cov U g, ψ (transl τ l P) = χ l P.1 ^ 2 * ψ P := by
    intro l hl P hP
    have e := hψ.2.2 l hl P hP
    rw [hpullK (-1) l hl P hP] at e
    have ht := thetaFac_ne_zero τ l P
    have hc := hχ0 l hl P.1 hP.1
    simp only [hK, Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, one_pow, pow_one, _root_.zpow_neg,
      zpow_one] at e
    have hcc : χ l P.1 ^ 2 * (χ l P.1)⁻¹ = χ l P.1 := by field_simp
    have e2 : thetaFac τ l P * (χ l P.1)⁻¹ * (ψ (transl τ l P) - χ l P.1 ^ 2 * ψ P) = 0 := by
      linear_combination e - thetaFac τ l P * ψ P * hcc
    rcases mul_eq_zero.1 e2 with h | h
    · exact absurd h (mul_ne_zero ht (inv_ne_zero hc))
    · exact sub_eq_zero.1 h
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hnn : 0 ≤ n * (n - 1) := by rcases le_or_gt n 0 with h | h <;> nlinarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hN : ((n.natAbs ^ 2 : ℕ) : ℤ) = n + 2 * k := by
    have h := Int.natAbs_sq n
    rw [Nat.cast_pow, h, hk]
    linear_combination hm
  have hmid : IsBundleIso U τ (stdLat g) (mulPullFactor n K)
      (fun l P => K l P ^ (n.natAbs ^ 2)) (fun P => ψ P ^ k) := by
    refine ⟨hψ.1.pow k, fun P hP => pow_ne_zero _ (hψ.2.1 P hP), fun l hl P hP => ?_⟩
    have hc := hχ0 l hl P.1 hP.1
    have hpow : χ l P.1 ^ (n.natAbs ^ 2) = χ l P.1 ^ n * (χ l P.1 ^ 2) ^ k := by
      rw [← zpow_natCast, hN, zpow_add₀ hc, ← pow_mul, ← zpow_natCast]
      push_cast
      ring_nf
    show ψ (transl τ l P) ^ k * mulPullFactor n K l P = K l P ^ (n.natAbs ^ 2) * ψ P ^ k
    rw [hpullK n l hl P hP, hψe l hl P hP, hK]
    simp only
    rw [mul_pow, mul_pow, hpow]
    ring
  exact ⟨_, iso_trans (iso_trans (iso_mulPull n h₀) hmid) (iso_symm (iso_pow _ h₀))⟩
end GlobalTheory.SquareIso
