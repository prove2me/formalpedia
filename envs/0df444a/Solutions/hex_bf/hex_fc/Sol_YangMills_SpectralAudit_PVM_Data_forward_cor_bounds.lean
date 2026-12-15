-- Prove2me | solution 1 for YangMills.SpectralAudit.PVM.Data.forward_cor_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:53:58.462951+00:00
-- url     : https://prove2.me/submissions/70cb77c5-0f0e-4df0-bf8c-d5274e515aaa

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
import Theorems.hex_51.hex_4e.Thm_YangMills_SpectralAudit_PVM_diagonalLaplace_le_of_no_low_mass
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

lemma Data.cor_eq_laplace (D : Data H) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    D.cor x t = diagonalLaplace (D.μ x) t := by
  rw [Data.cor, D.correlation x t ht, Complex.ofReal_re]
end YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

lemma Data.cor_nonneg (D : Data H) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ D.cor x t := by
  rw [D.cor_eq_laplace x ht]
  exact diagonalLaplace_nonneg _ _
end YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

lemma Data.gap_nonneg (D : Data H) (m : ℝ) (_hm : 0 < m) : GapAt D m →
    ∀ x, D.μ x (Ioo 0 m) = 0 := by
  intro hgap x
  apply (D.annihilates_iff (Ioo 0 m) x).mp
  rw [GapAt] at hgap
  rw [hgap, zero_apply]
end YangMills.SpectralAudit.PVM

namespace YangMills.SpectralAudit.PVM

lemma Data.nonvacuum_zero_measure (D : Data H) (x : H) :
    D.μ (D.nonvacuum x) {0} = 0 := by
  apply (D.annihilates_iff {0} (D.nonvacuum x)).mp
  have hset : {0} ∩ Ioi 0 = (∅ : Set ℝ) := by ext y; simp
  have hc : (D.E {0}).comp (D.E (Ioi 0)) = 0 := by
    rw [← D.E_inter, hset, D.E_empty]
  change D.E {0} (D.E (Ioi 0) x) = 0
  exact congrArg (fun F : H →L[ℂ] H => F x) hc
end YangMills.SpectralAudit.PVM

end YangMills.SpectralAudit.PVM

open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem solution (D : Data H) {m : ℝ} (hm : 0 < m)
    (hgap : GapAt D m) (y : H) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ D.cor (D.nonvacuum y) t ∧
      D.cor (D.nonvacuum y) t ≤ (D.μ (D.nonvacuum y)).real univ * Real.exp (-t * m) := by
  let _ := D.μ_finite (D.nonvacuum y)
  refine ⟨D.cor_nonneg _ ht, ?_⟩
  rw [D.cor_eq_laplace (D.nonvacuum y) ht]
  exact diagonalLaplace_le_of_no_low_mass ht hm.le
    (D.μ_support _) (D.gap_nonneg m hm hgap _) (D.nonvacuum_zero_measure y)
