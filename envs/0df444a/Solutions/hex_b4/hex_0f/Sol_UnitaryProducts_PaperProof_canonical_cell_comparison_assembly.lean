-- Prove2me | solution 1 for UnitaryProducts.PaperProof.canonical_cell_comparison_assembly
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:53:52.617093+00:00
-- url     : https://prove2.me/submissions/39927267-1928-403f-800d-0ee7456aae95

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Theorems.hex_97.hex_2f.Thm_UnitaryProducts_PaperProof_contDiff_uniformCorrectionPiece
public import Theorems.hex_47.hex_04.Thm_UnitaryProducts_PaperProof_sum_Icc_one_eq_sum_range
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_8e.hex_dc.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_eq_of_abs_sub_lt
public import Theorems.hex_95.hex_c6.Thm_UnitaryProducts_Paper_UnitStepsProse_normalized_rounded_evolutions
public import Theorems.hex_d1.hex_ce.Thm_UnitaryProducts_Paper_comparison_with_jumps
public import Theorems.hex_cc.hex_1d.Thm_UnitaryProducts_Prose_unitary_difference_norm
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
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN1 : 0 < N) (H Hd U Vt : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hVt : IsEvolution (fun t ↦ H (sample N (t / T))) Vt 0 T) (B E : ℝ)
    (hboundary : let Yr := allSampleCorrectorFamily T N H Hd hH
      ‖Yr 0 0‖ + ‖Yr N 0‖ +
        (∑ j ∈ Finset.Icc 1 N, ‖Yr j (-(1 / 2)) - Yr (j - 1) (1 / 2)‖) ≤ B)
    (hR : IntervalIntegrable
      (uniformPieceResidual T N H (uniformCorrectionPiece T N H Hd hH)) volume 0 1)
    (hres : (∫ s in (0 : ℝ)..1,
      ‖uniformPieceResidual T N H (uniformCorrectionPiece T N H Hd hH) s‖) ≤ E) :
    ‖Vt T - U T‖ ≤ B + E := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  -- The rounded evolution and the normalized generators TH and TĤ.
  let V := fun s ↦ Vt (T * s)
  obtain ⟨hu, hV⟩ := normalized_rounded_evolutions hT hU hVt
  let Yr := allSampleCorrectorFamily T N H Hd hH
  let R := uniformPieceResidual T N H (uniformCorrectionPiece T N H Hd hH)
  have hsplit : ‖star (U T) * V 1 - 1‖ ≤ ‖Yr 0 0‖ + ‖Yr N 0‖ +
      (∑ j ∈ Finset.Icc 1 N, ‖Yr j (-(1 / 2)) - Yr (j - 1) (1 / 2)‖) +
        (∫ s in (0 : ℝ)..1, ‖R s‖) := by
    let J := ∑ j ∈ Finset.Icc 1 N, ‖Yr j (-(1 / 2)) - Yr (j - 1) (1 / 2)‖
    let q := fun j : ℕ ↦ max 0 (min 1 (((j : ℝ) - 1 / 2) / N))
    have hcontract (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (A : 𝕄) :
        ‖star (U (T * s)) * A * V s‖ ≤ ‖A‖ := by
      have mem (W : 𝕄) := (Matrix.mem_unitaryGroup_iff' (A := W)).mpr
      rw [CStarRing.norm_mul_mem_unitary _ (mem _ (hV.2.2.1 s hs)),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (mem _ (hu.2.2.1 s hs)))]
    have hqj (j : ℕ) (hj : j < N) : q (j + 1) = ((j : ℝ) + 1 / 2) / N := by
      have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast (show j + 1 ≤ N by omega)
      have he : ((j + 1 : ℕ) : ℝ) - 1 / 2 = j + 1 / 2 := by push_cast; ring
      dsimp [q]; rw [he, min_eq_right ((div_le_one hn).mpr (by linarith)),
        max_eq_right (div_nonneg (by positivity) hn.le)]
    -- The normalized cut points are clamped to [0,1]; the first and last are 0 and 1.
    have hq0 : q 0 = 0 := by simp [q, div_nonpos_iff, hn.le]
    have hqN : q (N + 1) = 1 := by
      simp [q, max_eq_iff, le_div_iff₀ hn]
      constructor <;> linarith
    have hYr := contDiff_uniformCorrectionPiece T N H Hd hH
    have he := (comparison_with_jumps N q
      (monotone_const.max (monotone_const.min ((Nat.mono_cast.add_const _).div_const hn.le)))
      hq0 hqN
      (fun s ↦ T • H s) (fun s ↦ T • H (sample N s)) (fun s ↦ U (T * s)) V R
      (fun j s ↦ Yr j ((N : ℝ) * s - j)) ∅ countable_empty
      hu hV hR
      (fun j _ ↦ (hYr j).continuous.continuousOn)
      (by
        intro j _ s hs _
        -- Inside cell j, |Ns - j| < 1/2. Splitting the two clamps handles
        -- the first and last half-cells along with the interior cells.
        have hclock : clock (N * s) = (j : ℤ) := clock_eq_of_abs_sub_lt (by
          simp only [mem_Ioo, q, max_lt_iff, lt_min_iff, lt_max_iff, min_lt_iff,
            div_lt_iff₀ hn, lt_div_iff₀ hn, Nat.cast_add, Nat.cast_one] at hs
          rcases hs with ⟨⟨hs0, hs1 | hlo⟩, hhi | ⟨hs1', hhi'⟩⟩ <;>
            refine abs_lt.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith)
        refine ((((hYr j).differentiable one_ne_zero s).hasDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp only [R, uniformPieceResidual, hclock, globalResidual, uniformCorrectionPiece,
          Yr, Int.cast_natCast, smul_mul_assoc, mul_smul_comm, ← smul_sub]
        abel))
    simp only [smul_sub, ← add_sub_assoc] at he
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      mul_zero, mul_one, sub_self] at he
    rw [he, intervalIntegral.integral_smul, add_sub_assoc, ← smul_sub, ← smul_add, ← smul_sub,
      norm_smul, Complex.norm_I, one_mul]
    calc
      _ ≤ (∫ s in (0 : ℝ)..1, ‖R s‖) + (‖Yr N 0‖ + ‖Yr 0 0‖) + J := by
        apply norm_sub_le_of_le (norm_add_le_of_le ?_ ?_) ?_
        · exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Eventually.of_forall fun s hs ↦ hcontract s (Ioc_subset_Icc_self hs) (R s)) hR.norm
        · -- Unitary contraction bounds the two outer endpoint terms.
          simpa only [mul_one] using
            norm_sub_le_of_le (hcontract 1 ⟨zero_le_one, le_rfl⟩ (Yr N 0)) (le_refl ‖Yr 0 0‖)
        · dsimp only [J]
          rw [sum_Icc_one_eq_sum_range]
          simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          refine norm_sum_le_of_le _ fun j hj ↦ ?_
          refine (hcontract _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ _).trans_eq ?_
          norm_num only [hqj j (Finset.mem_range.mp hj), ← mul_div_assoc,
            mul_div_cancel_left₀ _ hn.ne', Nat.cast_add, Nat.cast_one,
            add_sub_add_left_eq_sub, add_sub_cancel_left]
      _ = _ := by ring
  have hglobal := hsplit.trans (add_le_add hboundary hres)
  have hunit := Matrix.mem_unitaryGroup_iff'.mpr (hU.2.2.1 T ⟨hT.le, le_rfl⟩)
  rw [← Prose.unitary_difference_norm ⟨U T, hunit⟩] at hglobal
  simp only [V, mul_one] at hglobal
  exact hglobal
end UnitaryProducts.PaperProof
