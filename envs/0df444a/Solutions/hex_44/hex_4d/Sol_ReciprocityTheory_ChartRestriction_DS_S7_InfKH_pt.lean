-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.InfKH.pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:36.47019+00:00
-- url     : https://prove2.me/submissions/b9d13e56-efc2-4f91-83dd-d57d81683b2f

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_7c.hex_cc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ContinuousOnFderivPhiP
import Definitions.hex_8d.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiPart
import Definitions.hex_95.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_TauPart
import Definitions.hex_da.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_DerivG
import Definitions.hex_10.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ByParts
import Definitions.hex_51.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ContinuousOnFderivPhiM
import Definitions.hex_92.hex_22.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_RhoEqRhoCAddRhoN
import Definitions.hex_cd.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LowMinusUpExpand
import Theorems.hex_fe.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_scal
import Theorems.hex_d3.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKH_Ssum_eq
import Theorems.hex_31.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKA_DkL_apply
import Theorems.hex_35.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKA_conj_mem_omega
import Theorems.hex_c5.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_S7_InfKA_toMK_inv_eq
import Theorems.hex_8d.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Ps1_toMK_inv_eq
import Theorems.hex_c2.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_S7_dtau_conj
import Theorems.hex_8f.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_phiM_part
import Theorems.hex_cd.hex_91.Thm_ReciprocityTheory_ChartRestriction_DS_S7_tau_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ}
open ReciprocityTheory.ChartRestriction.DS.S7.InfKH
variable {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.S7.InfKH
theorem _root_.solution (T : KType ε (lowK ε lam)) (μ : Fin n → ℤ) (hμ : IsMu lam μ) {x : Matrix (Fin n) (Fin n) ℂ}
    (hx : x.PosDef) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsBlock ε A) (hAh : Aᴴ = A) (k : KG ε) :
    fderiv ℂ (PhiM μ) (toMK k⁻¹ * x * toMK k) (toMK k⁻¹ * (A * x + x * A) * toMK k) •
        (T.op k * projW T * T.op k⁻¹) =
      Ssum T μ x A k - (T.dτ A * Gint T μ x k + Gint T μ x k * T.dτ A) := by
  have hmk : ∀ a b : KG ε, toMK (a * b) = toMK a * toMK b := fun _ _ => rfl
  have hop : ∀ a b : KG ε, T.op (a * b) = T.op a * T.op b := fun a b => by simp [KType.op, map_mul]
  have hop1 : T.op 1 = 1 := by simp [KType.op]
  have hkk : toMK k * toMK k⁻¹ = 1 := by rw [← hmk, mul_inv_cancel]; rfl
  have hok : T.op k * T.op k⁻¹ = 1 := by rw [← hop, mul_inv_cancel, hop1]
  have hok' : T.op k⁻¹ * T.op k = 1 := by rw [← hop, inv_mul_cancel, hop1]
  have hAJ : A * Jm ε = Jm ε * A := (kfa_comm_iff_block ε A).mpr hA
  have hk1 : toMK k * Jm ε = Jm ε * toMK k := (show toMK k ∈ Kset ε from k.2).2
  have hk2 : toMK k⁻¹ * Jm ε = Jm ε * toMK k⁻¹ := (show toMK k⁻¹ ∈ Kset ε from (k⁻¹).2).2
  have hH : toMK k⁻¹ * (A * x + x * A) * toMK k =
      (toMK k⁻¹ * A * toMK k) * (toMK k⁻¹ * x * toMK k) + (toMK k⁻¹ * x * toMK k) * (toMK k⁻¹ * A * toMK k) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (toMK k) (toMK k⁻¹), hkk, Matrix.one_mul]
  have hBJ : (toMK k⁻¹ * A * toMK k) * Jm ε = Jm ε * (toMK k⁻¹ * A * toMK k) := by
    calc toMK k⁻¹ * A * toMK k * Jm ε = toMK k⁻¹ * (A * (toMK k * Jm ε)) := by simp only [Matrix.mul_assoc]
      _ = toMK k⁻¹ * (A * Jm ε) * toMK k := by rw [hk1]; simp only [Matrix.mul_assoc]
      _ = toMK k⁻¹ * Jm ε * (A * toMK k) := by rw [hAJ]; simp only [Matrix.mul_assoc]
      _ = Jm ε * (toMK k⁻¹ * A * toMK k) := by rw [hk2]; simp only [Matrix.mul_assoc]
  have hBb : IsBlock ε (toMK k⁻¹ * A * toMK k) := (kfa_comm_iff_block ε _).mp hBJ
  have hBh : (toMK k⁻¹ * A * toMK k)ᴴ = toMK k⁻¹ * A * toMK k := by
    rw [InfKA.toMK_inv_eq]; simp [Matrix.conjTranspose_mul, hAh, Matrix.mul_assoc]
  have hdB : T.dτ (toMK k⁻¹ * A * toMK k) = T.op k⁻¹ * T.dτ A * T.op k := by
    have h := dtau_conj T k⁻¹ hA
    rw [inv_inv] at h
    exact h.symm
  have hk3 : ∀ X, T.op k * (T.op k⁻¹ * X) = X := fun X => by rw [← mul_assoc, hok, one_mul]
  have hdA : T.dτ A * (T.op k * projW T * T.op k⁻¹) + (T.op k * projW T * T.op k⁻¹) * T.dτ A =
      T.op k * (T.dτ (toMK k⁻¹ * A * toMK k) * projW T + projW T * T.dτ (toMK k⁻¹ * A * toMK k)) *
        T.op k⁻¹ := by
    rw [hdB]
    simp only [mul_assoc, mul_add, add_mul, hk3, hok, mul_one]
  have hconj : T.dτ A * Gint T μ x k + Gint T μ x k * T.dτ A =
      PhiM μ (toMK k⁻¹ * x * toMK k) • (T.op k * (T.dτ (lowMinusUp (toMK k⁻¹ * A * toMK k)) * projW T -
          projW T * T.dτ (lowMinusUp (toMK k⁻¹ * A * toMK k))) * T.op k⁻¹) +
        ((2 * ∑ a, ((lowK ε lam a : ℝ) : ℂ) * (toMK k⁻¹ * A * toMK k) a a) * PhiM μ (toMK k⁻¹ * x * toMK k)) •
          (T.op k * projW T * T.op k⁻¹) := by
    simp only [Gint]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hdA, tau_part T hBb hBh]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  rw [hH, phiM_part μ (InfKA.conj_mem_omega hx k), Ssum_eq T μ x A k hBb, InfKA.DkL_apply, hconj, scal (ε := ε) μ hμ]
  simp only [Gint]
  module
end ReciprocityTheory.ChartRestriction.DS.S7.InfKH
