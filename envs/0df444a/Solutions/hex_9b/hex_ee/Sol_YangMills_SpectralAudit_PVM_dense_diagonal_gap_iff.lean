-- Prove2me | solution 1 for YangMills.SpectralAudit.PVM.dense_diagonal_gap_iff
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:58:18.20571+00:00
-- url     : https://prove2.me/submissions/efc84337-e1f3-4e3e-81d5-aec101e0c0f1

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
import Theorems.hex_96.hex_51.Thm_YangMills_SpectralAudit_PVM_Data_gap_of_dense_sequential_bounds
import Theorems.hex_bf.hex_fc.Thm_YangMills_SpectralAudit_PVM_Data_forward_cor_bounds
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem solution (D : Data H) {m : ℝ} (hm : 0 < m)
    {𝒟 : Set H} (hdense : DenseTestFamily D 𝒟) :
    GapAt D m ↔ ∀ d ∈ 𝒟, ∃ C : ℝ, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
      ∀ k, D.cor (D.nonvacuum d) (s k) ≤ C * Real.exp (-m * s k) := by
  constructor
  · intro hgap d hd
    refine ⟨(D.μ (D.nonvacuum d)).real univ, fun k => (k : ℝ), tendsto_natCast_atTop_atTop, ?_⟩
    intro k
    simpa [mul_comm] using (D.forward_cor_bounds hm hgap d (Nat.cast_nonneg k)).2
  · exact D.gap_of_dense_sequential_bounds hm hdense
