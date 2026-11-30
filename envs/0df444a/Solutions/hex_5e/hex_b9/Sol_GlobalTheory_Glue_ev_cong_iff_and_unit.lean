-- Prove2me | solution 1 for GlobalTheory.Glue.ev_cong_iff_and_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:51:26.227068+00:00
-- url     : https://prove2.me/submissions/7f9af74f-0f81-4909-b885-e95aaf17f01f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueLinearDisjointnessCoeffLtOneStatement
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElementsStatement
import Definitions.hex_30.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamifiedDivisibilityOfUnramifiedDivisibilityStatement
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Theorems.hex_be.hex_87.Thm_GlobalTheory_Glue_EvInj_zp_eq
import Theorems.hex_8f.hex_a2.Thm_GlobalTheory_Glue_EvInj_psi_C
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_Glue_EvInj_psi_int
import Theorems.hex_93.hex_e5.Thm_GlobalTheory_Glue_EvInj_dvd_C_iff
import Theorems.hex_a5.hex_54.Thm_GlobalTheory_Glue_EvInj_cong_iff
import Theorems.hex_f3.hex_58.Thm_GlobalTheory_Glue_EvInj_key_k
import Theorems.hex_6e.hex_0b.Thm_GlobalTheory_K5_exists_valuation_isInt
import Theorems.hex_e1.hex_1c.Thm_GlobalTheory_T_exists_integral_basis_of_integral_algebraic_elements
import Theorems.hex_ac.hex_07.Thm_GlobalTheory_T_ramified_divisibility_of_unramified_divisibility
import Theorems.hex_21.hex_a1.Thm_GlobalTheory_T_residue_linear_disjointness_coeff_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory.Glue.EvInj
namespace GlobalTheory.Glue
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], ∀ (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : GlobalTheory.K5.Tower p Ω) (n : ℕ), ∀ (ψ : O0 p →+* Ω), IsReb T n ψ → ∀ (k : ℕ) (c : ℤ → Ω) (x x' : Ω), Ev ψ c x x' → ((Cong p k x 0 ↔ ∀ r, Cong p k (c r) 0) ∧ ((∃ r, c r ≠ 0 ∧ IsInt p (c r)⁻¹) → x ≠ 0 ∧ IsInt p x⁻¹)) := by
  intro p _ Ω _ _ hC T n ψ hψ k c x x' hEv
  obtain ⟨v, hv, -, hp0, hp1⟩ := GlobalTheory.K5.exists_valuation_isInt p Ω hC
  obtain ⟨d, e, a, he, hc, hx, -⟩ := hEv
  have hψv : ∀ y, v (ψ y) ≤ 1 := fun y => (hv _).2 (psi_int hψ y)
  have hzp : ∀ z : ℤ_[p], v (zp Ω z) ≤ 1 := fun z => (hv _).2 (by rw [zp]; exact isIntegral_algebraMap)
  have hev : ∀ t, v (e t) ≤ 1 := fun t => (hv _).2 (he t).1
  have hcv : ∀ r, v (c r) ≤ 1 := fun r => by
    rw [hc r]; exact v.map_sum_le fun t _ => by rw [map_mul]; exact mul_le_one' (hev t) (hzp _)
  have hxv : v x ≤ 1 := by
    rw [hx]; exact v.map_sum_le fun t _ => by rw [map_mul]; exact mul_le_one' (hev t) (hψv _)
  refine ⟨?_, ?_⟩
  · obtain ⟨E, F, π, κ, lam, hE, -, hπE, hκ, hκu, hesp⟩ := GlobalTheory.T.exists_integral_basis_of_integral_algebraic_elements p Ω hC v hv hp0 hp1 d e he
    have hπ1 : v π < 1 := by
      by_contra h
      push_neg at h
      have h2 : 1 ≤ v π ^ E := one_le_pow₀ h
      rw [hπE] at h2
      exact absurd hp1 (not_lt.2 h2)
    have hκv : ∀ j, v (κ j) ≤ 1 := fun j => (hv _).2 (hκ j).1
    have LeviInductionForms : ∀ b : Fin F → Lau p, v (∑ j, κ j * ψ (algebraMap (Lau p) (O0 p) (b j))) < 1 →
        ∀ j, (p : Lau p) ∣ b j := by
      intro b hb j
      have hr := GlobalTheory.T.residue_linear_disjointness_coeff_lt_one p Ω hC v hv hp1 T n ψ hψ F κ b (fun j => hκ j) hb
      rw [← pow_one (p : Lau p), GlobalTheory.K5.Basic.natCast_pow_dvd_iff]
      intro r
      by_contra hnd
      have h1 := hκu (fun j => (b j).coeff r) ⟨j, by simpa using hnd⟩
      have h2 := hr r
      rw [h1] at h2
      exact lt_irrefl _ h2
    have K1 := GlobalTheory.T.ramified_divisibility_of_unramified_divisibility p Ω v ψ E F π κ hE hp0 hp1 hπE hκv hψv LeviInductionForms
    have Kk := key_k v hp0 hp1 ψ π κ hπ1.le hκv hψv K1
    obtain ⟨B, hB⟩ : ∃ B : Fin F → Fin E → Lau p, ∀ j s, B j s = ∑ t, HahnSeries.C (lam t j s) * a t :=
      ⟨_, fun _ _ => rfl⟩
    have hx2 : x = S ψ π κ B := by
      simp only [S, hB, map_sum, map_mul, psi_C hψ, hx, hesp, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have hc2 : ∀ r, c r = S ψ π κ (fun j s => HahnSeries.C ((B j s).coeff r)) := by
      intro r
      simp only [S, psi_C hψ, hB, HahnSeries.coeff_sum, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        smul_eq_mul, zp_eq, map_sum, map_mul, hc, hesp, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
        rw [← HahnSeries.C_mul_eq_smul, map_mul, map_mul, psi_C hψ, psi_C hψ, zp_eq, zp_eq]
        ring
    rw [cong_iff v hv hp0, hx2, Kk]
    simp_rw [cong_iff v hv hp0, hc2, Kk, dvd_C_iff, GlobalTheory.K5.Basic.natCast_pow_dvd_iff]
    exact ⟨fun h r j s => h j s r, fun h j s r => h r j s⟩
  · rintro ⟨r, hr0, hri⟩
    have hcr : v (c r) = 1 := by
      refine le_antisymm (hcv r) ?_
      have h1 := (hv _).2 hri
      rw [map_inv₀] at h1
      have h0 : v (c r) ≠ 0 := (Valuation.ne_zero_iff v).2 hr0
      exact (inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h1
    have hx1 : v x = 1 := by
      refine le_antisymm hxv (not_lt.1 fun hlt => ?_)
      have h3 := GlobalTheory.T.residue_linear_disjointness_coeff_lt_one p Ω hC v hv hp1 T n ψ hψ d e a he (by rwa [← hx]) r
      rw [← hc r, hcr] at h3
      exact lt_irrefl _ h3
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, map_zero] at hx1
      exact zero_ne_one hx1
    exact ⟨hx0, (hv _).1 (by rw [map_inv₀, hx1, inv_one])⟩
end GlobalTheory.Glue
