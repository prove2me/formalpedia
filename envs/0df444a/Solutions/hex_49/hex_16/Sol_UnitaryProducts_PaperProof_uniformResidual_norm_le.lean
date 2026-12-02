-- Prove2me | solution 1 for UnitaryProducts.PaperProof.uniformResidual_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:06:43.117059+00:00
-- url     : https://prove2.me/submissions/3eb7509e-8300-4c28-a183-0f0c160c81d3

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Theorems.hex_ec.hex_fe.Thm_UnitaryProducts_PaperProof_uniformPieceResidual_local_cell
public import Theorems.hex_d8.hex_cc.Thm_UnitaryProducts_PaperProof_uniform_local_bounds
public import Theorems.hex_5d.hex_15.Thm_UnitaryProducts_Paper_UnitStepsProse_local_taylor_chain
public import Theorems.hex_a5.hex_c6.Thm_UnitaryProducts_Paper_UnitStepsProse_sample_mem
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 0 < N)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ}
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    :
    let Y := uniformCorrectionPiece T N H Hd hH
    ‖uniformPieceResidual T N H Y s‖ ≤
      T / (N : ℝ) ^ 2 * |((N : ℝ) * s - clock (N * s))| *
        (M * |((N : ℝ) * s - clock (N * s))| / 2 + N * L * ‖Y (clock (N * s)) s‖) := by
  intro Y
  have hc := continuousOn_of_norm_sub_le hl
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let r : ℝ := clock (N * s)
  -- The local clock τ = Ns - q(Ns) measures time from the rounded sample.
  let τ := ((N : ℝ) * s - clock (N * s))
  let K := fun u : ℝ ↦ (T / N) • H ((r + u) / N)
  let Kd := fun u : ℝ ↦ (T / (N : ℝ)^2) • Hd ((r + u) / N)
  have hq := sample_mem (N := N) hs
  change r/N ∈ Icc (0 : ℝ) 1 at hq
  have he : (r + τ)/N = s := by
    dsimp only [r, τ]
    field_simp
    ring
  have hi : ‖∫ u in (0 : ℝ)..τ, Kd u-Kd 0‖ ≤ (T/(N:ℝ)^3)*M*(τ^2/2) := by
    have hb := local_taylor_chain hT hn hd hl hq (he.symm ▸ hs)
    simp only [Kd, add_zero]
    exact (hb.1.symm.trans_le (hb.2.1.trans_eq hb.2.2)).trans_eq (by ring)
  have hK : ‖K τ-K 0‖ ≤ (T/(N:ℝ)^2)*L*|τ| := by
    have hb := (uniform_local_bounds (N := N) hT H Hd hd hbd hl hq hs).2.1
    simpa only [K, he, add_zero, mul_sub, mul_div_cancel₀ _ hn.ne', τ] using hb
  rw [uniformPieceResidual_local_cell T hN H Hd hH hd hc hs,
    norm_smul_of_nonneg hn.le]
  have hprod := norm_mul_le_of_le hK (le_refl ‖Y (clock (N * s)) s‖)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_of_le hi
    (by simpa only [norm_smul, Complex.norm_I, one_mul] using hprod)) hn.le).trans_eq ?_
  dsimp [τ]
  rw [← sq_abs (((N : ℝ) * s - clock (N * s)))]
  field_simp
end UnitaryProducts.PaperProof
