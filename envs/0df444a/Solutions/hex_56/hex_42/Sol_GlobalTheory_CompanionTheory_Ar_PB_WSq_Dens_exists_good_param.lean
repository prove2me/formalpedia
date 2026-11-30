-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens.exists_good_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:08:04.829774+00:00
-- url     : https://prove2.me/submissions/80959dfc-7ffd-4edd-a2dd-e876d0f24337

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_e1.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricVectorLogResolution
import Theorems.hex_10.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Dens_det_submatrix_lowerUni
import Theorems.hex_70.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Dens_finite_minor_line
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
theorem _root_.solution {Ψ : Type} [Fintype Ψ] {N : ℕ} (h₀ T : Ψ → Matrix (Fin N) (Fin N) ℂ)
    (hT : ∀ τ', IsLowerUni (T τ')) (J : Fin N → Finset (Fin N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℂ, ‖s‖ < ε ∧ ∀ (τ' : Ψ) (i : Fin N), minorIJ (hline h₀ s τ') (J i) (J i) ≠ 0 ∧
      minorIJ (hline h₀ s τ' * T τ') (J i) (J i) ≠ 0 := by
  let bad : Set ℂ := ⋃ τ' : Ψ, ⋃ i : Fin N,
    ({s | minorIJ (hline h₀ s τ') (J i) (J i) = 0} ∪ {s | minorIJ (hline h₀ s τ' * T τ') (J i) (J i) = 0})
  have hfin : bad.Finite := by
    refine Set.finite_iUnion fun τ' => Set.finite_iUnion fun i => Set.Finite.union ?_ ?_
    · refine finite_minor_line (h₀ τ') 1 (J i) ?_
      rw [Matrix.submatrix_one _ ((J i).orderEmbOfFin rfl).injective, Matrix.det_one]
      exact one_ne_zero
    · have e : ∀ s : ℂ, hline h₀ s τ' * T τ' = (1 - s) • (h₀ τ' * T τ') + s • T τ' := by
        intro s
        simp [hline, add_mul]
      simp only [e]
      refine finite_minor_line (h₀ τ' * T τ') (T τ') (J i) ?_
      rw [det_submatrix_lowerUni (hT τ')]
      exact one_ne_zero
  have hd : Dense badᶜ := hfin.countable.dense_compl ℝ
  obtain ⟨s, hs, hsb⟩ := hd.inter_open_nonempty (Metric.ball 0 ε) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hε⟩
  refine ⟨s, by simpa using hs, fun τ' i => ?_⟩
  constructor
  · intro h0
    exact hsb (Set.mem_iUnion.2 ⟨τ', Set.mem_iUnion.2 ⟨i, Or.inl h0⟩⟩)
  · intro h0
    exact hsb (Set.mem_iUnion.2 ⟨τ', Set.mem_iUnion.2 ⟨i, Or.inr h0⟩⟩)
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
