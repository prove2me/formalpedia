-- Prove2me | solution 1 for UnitaryProducts.PaperProof.midpoint_duhamel_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:16.839713+00:00
-- url     : https://prove2.me/submissions/3bed18ad-e53b-49b5-b047-85cd433fdd59

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
public import Theorems.hex_b2.hex_0d.Thm_UnitaryProducts_PaperProof_checkpoint_midpoint_mem
public import Theorems.hex_06.hex_3d.Thm_P2M_UnitaryProducts_Prose_regulated_map__0a570e291027
public import Theorems.hex_02.hex_1c.Thm_UnitaryProducts_PaperProof_duhamel_bound
public import Theorems.hex_da.hex_0d.Thm_UnitaryProducts_PaperProof_scalarEntryMap_and_error_isHermitian
public import Theorems.hex_05.hex_d1.Thm_UnitaryProducts_Paper_evolution_over_time
public import Theorems.hex_42.hex_9e.Thm_UnitaryProducts_Paper_piecewise_regulated
public import Theorems.hex_2b.hex_ea.Thm_UnitaryProducts_Prose_midpointProductOver_eq_evolution_of_pieces
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (F : ℝ → ℝ) (hodd : ∀ x, F (-x) = -F x) (n : ℕ) (s : ℕ → ℝ)
    (hs : IsCheckpointPartition n s) :
    ‖midpointProductOver ((levelFunctionData F).2 H) T n s - U T‖ ≤
      T * (∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1),
        ‖H x - (levelFunctionData F).1 (H ((s j + s (j + 1)) / 2))‖) := by
  classical
  let A := fun x ↦ scalarEntryMap F (H x)
  let G := fun j ↦ A ((s j + s (j + 1)) / 2)
  have hA : ∀ x ∈ Icc (0 : ℝ) 1, (A x).IsHermitian :=
    fun x hx ↦ (scalarEntryMap_and_error_isHermitian F hodd (hH x hx)).1
  -- Give K the value zero at checkpoints; their values do not affect the evolution.
  let cell := fun x j ↦ j < n ∧ x ∈ Ioo (s j) (s (j + 1))
  let K : ℝ → 𝕄 := fun x ↦ if h : ∃ j, cell x j then G h.choose else 0
  have hpieces : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)), K x = G j := by
    intro j hj x hx
    have hex : ∃ k, cell x k := ⟨j, hj, hx⟩
    have hc := hex.choose_spec
    have he : hex.choose = j := by
      rcases lt_trichotomy hex.choose j with hlt | he | hgt
      · have hh := hs.1 (Nat.succ_le_of_lt hlt)
        exact False.elim (by linarith [hc.2.2, hx.1])
      · exact he
      · have hh := hs.1 (Nat.succ_le_of_lt hgt)
        exact False.elim (by linarith [hc.2.1, hx.2])
    simp only [K, dif_pos hex, he]
  have hK : ∀ x ∈ Icc (0 : ℝ) 1, (K x).IsHermitian := by
    intro x _
    dsimp only [K]
    split_ifs with hx
    · exact hA _ (checkpoint_midpoint_mem hs hx.choose_spec.1)
    · exact Matrix.isHermitian_zero
  have hKr : IsRegulated K 0 1 := by
    simpa only [hs.2.1, hs.2.2] using piecewise_regulated K s G n hpieces
  obtain ⟨V, hV, hW⟩ :=
    midpointProductOver_eq_evolution_of_pieces hT hA hK n s hs hpieces
  -- Change time to s, then apply Duhamel once on the whole interval [0,1].
  have hUr := evolution_over_time hT hU
  have hVr := evolution_over_time hT hV
  -- Pair B with itself and project the first coordinate: scaling preserves both one-sided limits.
  have scale_reg (B : ℝ → 𝕄) (hB : IsRegulated B 0 1) :
      IsRegulated (fun x ↦ T • B x) 0 1 :=
    regulated_map₂ hB hB (fun p ↦ T • p.1) (continuous_fst.const_smul T)
  have hD := duhamel_bound zero_le_one
    (scale_reg H hreg) (scale_reg K hKr) hUr hVr
  have hi : IntervalIntegrable (fun x ↦ ‖H x - K x‖) volume 0 1 :=
    ((hreg.intervalIntegrable_on zero_le_one).sub
      (hKr.intervalIntegrable_on zero_le_one)).norm
  have hic (j : ℕ) (hj : j < n) :
      IntervalIntegrable (fun x ↦ ‖H x - K x‖) volume (s j) (s (j + 1)) := by
    apply hi.mono_set
    rw [uIcc_of_le (hs.1 (Nat.le_succ j)), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (hs.2.1 ▸ hs.1 (Nat.zero_le j))
      (hs.2.2 ▸ hs.1 (Nat.succ_le_of_lt hj))
  have hsum : (∫ x in (0 : ℝ)..1, ‖H x - K x‖) =
      ∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), ‖H x - G j‖ := by
    have hadd := intervalIntegral.sum_integral_adjacent_intervals hic
    rw [hs.2.1, hs.2.2] at hadd
    rw [← hadd]
    refine Finset.sum_congr rfl fun j hj ↦ intervalIntegral.integral_congr_ae ?_
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ s (j + 1) := ae_iff.mpr (by simp)
    filter_upwards [hn] with x hx hmem
    rw [uIoc_of_le (hs.1 (Nat.le_succ j))] at hmem
    rw [hpieces j (Finset.mem_range.mp hj) x
      ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩]
  -- Duhamel (2.3) against the cellwise sample, after changing to normalized time.
  have hfirst : ‖midpointProductOver A T n s - U T‖ ≤
      T * (∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1), ‖H x - G j‖) := by
    simp only [mul_one, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hT,
      intervalIntegral.integral_const_mul] at hD
    rwa [hsum, ← hW] at hD
  exact hfirst
end UnitaryProducts.PaperProof
