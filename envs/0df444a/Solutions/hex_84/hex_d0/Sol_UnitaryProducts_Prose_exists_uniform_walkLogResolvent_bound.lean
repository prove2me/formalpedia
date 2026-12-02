-- Prove2me | solution 1 for UnitaryProducts.Prose.exists_uniform_walkLogResolvent_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:00.966158+00:00
-- url     : https://prove2.me/submissions/e6af0095-57d4-4be2-9f87-2411c2596b12

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_39.hex_a9.Thm_UnitaryProducts_Prose_bounded_walkLogResolvent
public import Theorems.hex_5f.hex_b3.Thm_UnitaryProducts_Prose_eventually_window_avoids_cut
public import Theorems.hex_48.hex_c7.Thm_UnitaryProducts_cfc_unit_chord
public import Theorems.hex_03.hex_7f.Thm_UnitaryProducts_chord_ne_zero_of_slitPlane
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
attribute [local instance] matrixCStarAlgebra
open UnitaryProducts.Paper
open scoped Pointwise
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (a : ℝ → ℝ) (w : ℝ) (W : ℝ → 𝕄)
    (hw : w < 2 * π) (ha : ContinuousOn a (Icc (0 : ℝ) 1))
    (hW : ContinuousOn W (Icc (0 : ℝ) 1)) (hunit : (walk W 1).1)
    (harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ x ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (x : ℂ)))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| ≤ δ →
      spectrum ℂ (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s) ⊆
        Complex.slitPlane ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        ‖walkLogResolvent (Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ)) • W s) u‖ ≤ C := by
  let z := Complex.exp (I * ((a s₀ + w / 2 : ℝ) : ℂ))
  let V : ℝ → 𝕄 := fun s ↦ z • W s
  have hev := eventually_window_avoids_cut (ha s₀ hs₀)
    (show 0 < 2 * π - w by linarith)
  simp only [sub_sub_cancel] at hev
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let K := Icc (0 : ℝ) 1 ∩ Icc (s₀ - ε / 2) (s₀ + ε / 2)
  have hphase (s : ℝ) (hs : s ∈ K) : spectrum ℂ (V s) ⊆ Complex.slitPlane := by
    have hd : dist s s₀ < ε := by
      rw [Real.dist_eq]
      have hb : |s - s₀| ≤ ε / 2 := abs_le.mpr
        ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
      linarith
    have ht := (he ⟨hd, hs.1⟩).2
    intro q hq
    rw [show V s = z • W s from rfl,
      spectrum.smul_eq_smul z (W s) (spectrum.nonempty _)] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    obtain ⟨x, hx, rfl⟩ := harc s hs.1 y hy
    have hex : z • Complex.exp (-I * (x : ℂ)) =
        Complex.exp (-I * ((x - (a s₀ + w / 2) : ℝ) : ℂ)) := by
      rw [smul_eq_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    change z • Complex.exp (-I * (x : ℂ)) ∈ Complex.slitPlane
    rw [hex]
    exact (ht x hx).2
  have hn (s : ℝ) (hs : s ∈ K) : IsStarNormal (V s) := by
    have hz : z ∈ unitary ℂ := by
      apply Unitary.mem_iff_star_mul_self.mpr
      change (starRingEnd ℂ) z * z = 1
      rw [Complex.conj_mul']
      dsimp [z]
      rw [Complex.norm_exp_I_mul_ofReal]
      norm_num
    have hv := Unitary.smul_mem_of_mem hz
      (Matrix.mem_unitaryGroup_iff'.mpr (hunit s hs.1))
    exact ⟨hv.1.trans hv.2.symm⟩
  have hu : ∀ s ∈ K, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1)) := by
    intro s hs u hu
    letI := hn s hs
    rw [← cfc_unit_chord (V s) u]
    apply isUnit_cfc (p := IsStarNormal) (fun q : ℂ ↦ 1 + u • (q - 1)) (V s)
      (by fun_prop) (hn s hs)
    exact fun q hq ↦ chord_ne_zero_of_slitPlane (hphase s hs hq) hu
  have hVc : ContinuousOn V K :=
    (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ z) (Icc (0 : ℝ) 1)).smul hW).mono
      (show K ⊆ Icc (0 : ℝ) 1 from inter_subset_left)).congr fun _ _ ↦ rfl
  obtain ⟨C, hC⟩ := bounded_walkLogResolvent
    (isCompact_Icc.inter isCompact_Icc) hVc hu
  refine ⟨ε / 2, half_pos hε, C, fun s hs hd ↦ ?_⟩
  have hsK : s ∈ K := ⟨hs, by
    have hb := abs_le.mp hd
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  exact ⟨hphase s hsK, hC s hsK⟩
end UnitaryProducts.Prose
