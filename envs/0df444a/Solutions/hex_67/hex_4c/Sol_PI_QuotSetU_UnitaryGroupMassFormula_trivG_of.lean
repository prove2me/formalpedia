-- Prove2me | solution 1 for PI.QuotSetU.UnitaryGroupMassFormula.trivG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:17.900437+00:00
-- url     : https://prove2.me/submissions/06ef31d6-9860-4a6b-b308-a35d6dd3d584

import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Theorems.hex_77.hex_41.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_mul_self
import Theorems.hex_ca.hex_34.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_inv
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_0d.hex_86.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_det
import Theorems.hex_9a.hex_39.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_inv
import Theorems.hex_40.hex_f4.Thm_PI_QuotSetU_UnitaryGroupMassFormula_hpk_mem
import Theorems.hex_7c.hex_dd.Thm_PI_QuotSetU_UnitaryGroupMassFormula_pow_bdd_le_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Matrix
noncomputable section
namespace PI.QuotSetU.UnitaryGroupMassFormula
open PI PI.QuotSetU
private lemma one_mem_dualWeyl_complex (k r : ℕ) :
    (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) ∈ UH (Hpk k r) := by
  rw [UH.eq_1]
  simp
end PI.QuotSetU.UnitaryGroupMassFormula
end
end

set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula
open PI PI.QuotSetU
namespace PI.QuotSetU.UnitaryGroupMassFormula
theorem _root_.solution (hPol : PolarUH) (hK : KCompact) : TrivG := by
  intro k r D hD g hg
  rw [ModProps.eq_1] at hD
  obtain ⟨hpos, hmul, hconj, hbdd⟩ := hD
  have hH : Hpk k r ∈ UH (Hpk k r) := hpk_mem k r
  have one_mem := one_mem_dualWeyl_complex k r
  have hD1 : D 1 = 1 := by
    have h1 := hmul 1 one_mem 1 one_mem
    rw [Matrix.one_mul] at h1
    have h0 := hpos 1 one_mem
    exact mul_left_cancel₀ h0.ne' (h1.symm.trans (mul_one (D 1)).symm)
  have inv_D : ∀ x ∈ UH (Hpk k r), D x * D x⁻¹ = 1 := by
    intro x hx
    rw [← hmul x hx x⁻¹ (uh_inv hx), Matrix.mul_nonsing_inv x (uh_det hx), hD1]
  obtain ⟨M, hM⟩ := hbdd {u | u ∈ UH (Hpk k r) ∧ uᴴ * u = 1} (fun v hv => hv.1) (hK k r)
  have powle : ∀ v, v ∈ UH (Hpk k r) → vᴴ * v = 1 → D v ≤ 1 := by
    intro v hv hvu
    have hvn : ∀ n : ℕ, v ^ n ∈ UH (Hpk k r) ∧ (v ^ n)ᴴ * v ^ n = 1 ∧ D (v ^ n) = D v ^ n := by
      intro n
      induction n with
      | zero =>
        refine ⟨by rw [pow_zero]; exact one_mem, by rw [pow_zero]; simp, ?_⟩
        rw [pow_zero v, pow_zero (D v)]
        exact hD1
      | succ n ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        refine ⟨by rw [pow_succ]; exact uh_mul h1 hv, ?_, ?_⟩
        · rw [pow_succ, Matrix.conjTranspose_mul]
          calc vᴴ * (v ^ n)ᴴ * (v ^ n * v) = vᴴ * ((v ^ n)ᴴ * v ^ n) * v := by
                simp only [Matrix.mul_assoc]
            _ = 1 := by rw [h2, Matrix.mul_one, hvu]
        · rw [pow_succ v n, hmul _ h1 _ hv, h3, pow_succ (D v) n]
    refine pow_bdd_le_one (M := M) (hpos v hv) (fun n => ?_)
    rw [← (hvn n).2.2]
    exact hM _ ⟨(hvn n).1, (hvn n).2.1⟩
  obtain ⟨u, p, hu, huu, hp, hph, rfl⟩ := hPol k r g hg
  have hu1 : D u = 1 := by
    have hui : u⁻¹ = uᴴ := Matrix.inv_eq_left_inv huu
    have hdu : IsUnit u.det := Matrix.isUnit_det_of_left_inverse huu
    have a1 := powle u hu huu
    have a2 := powle u⁻¹ (uh_inv hu) (by
      rw [hui, Matrix.conjTranspose_conjTranspose, ← hui]
      exact Matrix.mul_nonsing_inv u hdu)
    have a3 := inv_D u hu
    have a4 := hpos u hu
    have a5 := hpos u⁻¹ (uh_inv hu)
    nlinarith
  have hHunit : IsUnit (Hpk k r) := (Matrix.isUnit_iff_isUnit_det _).2 (uh_det hH)
  have hnorm : ∀ x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ,
      Hpk k r * x * (Hpk k r)⁻¹ ∈ UH (Hpk k r) ↔ x ∈ UH (Hpk k r) := by
    intro x
    rw [hpk_inv]
    constructor
    · intro hx
      have h4 := uh_mul (uh_mul hH hx) hH
      have e : Hpk k r * (Hpk k r * x * Hpk k r) * Hpk k r = x := by
        calc Hpk k r * (Hpk k r * x * Hpk k r) * Hpk k r
            = (Hpk k r * Hpk k r) * x * (Hpk k r * Hpk k r) := by simp only [Matrix.mul_assoc]
          _ = x := by rw [hpk_mul_self, Matrix.one_mul, Matrix.mul_one]
      rwa [e] at h4
    · intro hx
      exact uh_mul (uh_mul hH hx) hH
  have hp1 : D p = 1 := by
    have hpH : p * Hpk k r * p = Hpk k r := by
      have h0 : pᴴ * Hpk k r * p = Hpk k r := hp
      rwa [hph] at h0
    have hpinv : p⁻¹ = Hpk k r * p * Hpk k r := by
      apply Matrix.inv_eq_left_inv
      calc Hpk k r * p * Hpk k r * p = Hpk k r * (p * Hpk k r * p) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hpH, hpk_mul_self]
    have e1 := hconj (Hpk k r) hHunit hnorm p hp
    rw [hpk_inv, ← hpinv] at e1
    have a3 := inv_D p hp
    rw [e1] at a3
    have a4 := hpos p hp
    nlinarith
  rw [hmul u hu p hp, hu1, hp1, one_mul]
end PI.QuotSetU.UnitaryGroupMassFormula
