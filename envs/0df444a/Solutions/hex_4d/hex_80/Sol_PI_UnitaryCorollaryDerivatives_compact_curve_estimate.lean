-- Prove2me | solution 1 for PI.UnitaryCorollaryDerivatives.compact_curve_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:16:31.809173+00:00
-- url     : https://prove2.me/submissions/5a46c9f9-db2e-4568-bbde-b201f2089604

import Definitions.hex_e6.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CoreStar
import Definitions.hex_2b.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CompCA
import Definitions.hex_f6.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_CompactCurveEstimate
import Theorems.hex_75.hex_7a.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_cw_LR
import Theorems.hex_c8.hex_97.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_gN_nn
import Theorems.hex_21.hex_24.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_faa
import Theorems.hex_aa.hex_18.Thm_P2M_PI_UnitaryCorollaryDerivatives_CCA_Dw_add__1dc732627764
import Theorems.hex_16.hex_b7.Thm_PI_UnitaryCorollaryDerivatives_CCA_Dw_snoc
import Theorems.hex_13.hex_d0.Thm_PI_UnitaryCorollaryDerivatives_CCA_Dx_comp
import Theorems.hex_6b.hex_c1.Thm_PI_UnitaryCorollaryDerivatives_CCA_leibC
import Theorems.hex_c0.hex_39.Thm_PI_UnitaryCorollaryDerivatives_CCA_sm_Dx
import Theorems.hex_5d.hex_b9.Thm_PI_UnitaryCorollaryDerivatives_CCA_sm_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
namespace PI.UnitaryCorollaryDerivatives
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace LatticeLocalGlobalTheory
open Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CCA
variable {k r : ℕ}
end LatticeLocalGlobalTheory
private theorem Dw_comp_eq_zero_of_not_mem_tsupport {k r : ℕ} (ψ : B.Mat k r → ℂ) (hψ : ContDiff ℝ ∞ ψ) :
    ∀ m : ℕ, ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → ∀ w : List (Bool × B.Mat k r), w.length ≤ m →
      ∀ g, ψ g ∉ tsupport χ → P.BetaSesquilinearity.Dw w (fun g => χ (ψ g)) g = 0 := by
  intro m
  induction m with
  | zero =>
    intro χ hχ w hw g hg
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    subst this
    show χ (ψ g) = 0
    first
    | exact image_eq_zero_of_notMem_tsupport hg
    | exact image_eq_zero_of_nmem_tsupport hg
  | succ m ih =>
    intro χ hχ w hw g hg
    rcases Nat.lt_or_ge w.length (m + 1) with hlt | hge
    · exact ih χ hχ w (by omega) g hg
    · obtain ⟨w', x, rfl⟩ : ∃ w' x, w = w' ++ [x] := by
        rcases List.eq_nil_or_concat w with h0 | ⟨w', x, hx⟩
        · subst h0; simp at hge
        · exact ⟨w', x, by rw [hx, List.concat_eq_append]⟩
      have hlen' : w'.length ≤ m := by simp at hw; omega
      rw [CCA.Dw_snoc, CCA.Dx_comp x hχ hψ]
      have hA : ContDiff ℝ ∞ (fun g => fderiv ℝ χ (ψ g) 1) := (CCA.sm_fd hχ 1).comp hψ
      have hB : ContDiff ℝ ∞ (fun g => fderiv ℝ χ (ψ g) Complex.I) := (CCA.sm_fd hχ Complex.I).comp hψ
      have hR : ContDiff ℝ ∞ (fun g => CCA.reC (P.BetaSesquilinearity.Dx x ψ g)) := CCA.reC.contDiff.comp (CCA.sm_Dx x hψ)
      have hI : ContDiff ℝ ∞ (fun g => CCA.imC (P.BetaSesquilinearity.Dx x ψ g)) := CCA.imC.contDiff.comp (CCA.sm_Dx x hψ)
      rw [CCA.Dw_add' w' (hA.mul hR) (hB.mul hI)]
      have key : ∀ (L : ℂ →L[ℝ] ℂ) (v : ℂ),
          P.BetaSesquilinearity.Dw w' (fun g => fderiv ℝ χ (ψ g) v * L (P.BetaSesquilinearity.Dx x ψ g)) g = 0 := by
        intro L v
        have hM := CCA.leibC g w' (fun g => fderiv ℝ χ (ψ g) v) (fun g => L (P.BetaSesquilinearity.Dx x ψ g))
          ((CCA.sm_fd hχ v).comp hψ) (L.contDiff.comp (CCA.sm_Dx x hψ)) 0 (by
            intro w₁ w₂ s1 _ _
            have hg' : ψ g ∉ tsupport (fun z => fderiv ℝ χ z v) :=
              fun h => hg (tsupport_fderiv_apply_subset (𝕜 := ℝ) v h)
            rw [ih _ (CCA.sm_fd hχ v) w₁ (by have := s1.length_le; omega) g hg']
            simp)
        simpa using hM
      beta_reduce
      rw [key CCA.reC 1, key CCA.imC Complex.I, add_zero]
end PI.UnitaryCorollaryDerivatives
end
end

set_option autoImplicit false
open Matrix
open scoped ComplexConjugate ContDiff
noncomputable section
open PI PI.UnitaryCorollaryDerivatives
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PI.UnitaryCorollaryDerivatives
theorem _root_.solution : CompC := by
  intro k r ψ χ cost n C₀ hψ hχ hχc H
  obtain ⟨C, hC0, hC⟩ := LatticeLocalGlobalTheory.faa n cost ψ hψ (tsupport χ) (max C₀ 0) (le_max_right _ _) (by
      rintro w ⟨u, v, hu, hv, hl, rfl⟩ hne g hg hgK
      have hne' : u ++ v ≠ [] := by
        rintro h0
        rw [List.append_eq_nil_iff] at h0
        obtain ⟨rfl, rfl⟩ := h0
        exact hne (by simp [P.BetaSesquilinearity.wL, P.BetaSesquilinearity.wR])
      have key := H u v hu hv hl hne' g hg hgK
      rw [P.BetaSesquilinearity.dLR_eq, Real.rpow_natCast, ← LatticeLocalGlobalTheory.cw_LR] at key
      exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (LatticeLocalGlobalTheory.gN_nn g) _)))
    n χ hχ hχc
  refine ⟨C, fun u v hu hv hl g hg => ?_⟩
  rw [P.BetaSesquilinearity.dLR_eq, zero_add, Real.rpow_natCast, ← LatticeLocalGlobalTheory.cw_LR]
  have hlen : (P.BetaSesquilinearity.wL u ++ P.BetaSesquilinearity.wR v).length ≤ n := by simpa [P.BetaSesquilinearity.wL, P.BetaSesquilinearity.wR] using hl
  by_cases hgK : ψ g ∈ tsupport χ
  · exact hC _ ⟨u, v, hu, hv, hl, rfl⟩ hlen g hg hgK
  · rw [Dw_comp_eq_zero_of_not_mem_tsupport ψ hψ n χ hχ _ hlen g hgK, norm_zero]
    exact mul_nonneg hC0 (pow_nonneg (LatticeLocalGlobalTheory.gN_nn g) _)
end PI.UnitaryCorollaryDerivatives
