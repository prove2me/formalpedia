-- Prove2me | solution 1 for GlobalTheory.LieSlopeProof.line_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:37:42.25192+00:00
-- url     : https://prove2.me/submissions/97572022-66d5-4bb2-b4e8-565e67e90733

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_dd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AverageEmbeddingsFieldExtensionStatement
import Definitions.hex_04.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBoundLogAverageLeStatement
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBaseChangeLineDegreeStatement
import Definitions.hex_63.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineDegreeLowerBoundStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumRangeCastId
import Theorems.hex_a0.hex_35.Thm_GlobalTheory_LieSlopeProof_cJ_nonneg
import Theorems.hex_c1.hex_bc.Thm_GlobalTheory_LieSlopeProof_jetBd_pos
import Theorems.hex_97.hex_af.Thm_GlobalTheory_LieSlopeProof_sum_range_cast_id
import Theorems.hex_d7.hex_9a.Thm_GlobalTheory_T_average_embeddings_field_extension
import Theorems.hex_e8.hex_90.Thm_GlobalTheory_T_jet_bound_log_average_le
import Theorems.hex_d0.hex_67.Thm_GlobalTheory_T_jet_slope_degree_inequality
import Theorems.hex_13.hex_00.Thm_GlobalTheory_T_lattice_base_change_line_degree
import Theorems.hex_d3.hex_18.Thm_GlobalTheory_T_log_height_bound_from_inequality
import Theorems.hex_9d.hex_84.Thm_GlobalTheory_T_semi_fibration_lie_lattice_full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieSlopeProof
theorem solution (hM : GlobalTheory.Published.MatrixLemma) (hJ : SecJets4) (g' : ℕ) : ∃ C : ℝ,
    ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K), F.P₀.g = g' → 0 < F.P₀.g → ∀ h, F.IsHerm h →
    ∀ (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] (h' : HermFam K' (Fin F.P₀.g → K'))
      (x : Fin F.P₀.g → K'), IsBC h h' → x ≠ 0 →
      deg h' (lineLat (latBC K' F.lieLat) x) ≤ Real.log (2 + max (F.falt h) 0) + C := by
  obtain ⟨C, hC⟩ := GlobalTheory.T.log_height_bound_from_inequality g' (cJ g') (cJ_nonneg g')
  refine ⟨C, ?_⟩
  intro K _ _ F hg hgpos h hh K' _ _ _ h' x hbc hx
  subst hg
  obtain ⟨hfull, -, -, hρex⟩ := GlobalTheory.T.semi_fibration_lie_lattice_full K F
  obtain ⟨ρ, hρ, hρpos⟩ := hρex hgpos
  have hMat := hM K F h ρ hh hρ
  set H := max (F.falt h) 0 with hH
  have hH0 : 0 ≤ H := le_max_right _ _
  have hlg : 0 ≤ Real.log (F.P₀.g.factorial : ℝ) := Real.log_natCast_nonneg _
  have hMat' : (∑ σ, (ρ σ ^ 2)⁻¹) / (Module.finrank ℚ K : ℝ) ≤ 14 * (1 + H + Real.log (Nat.factorial F.P₀.g)) := by
    refine hMat.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hx1 : F.falt h - (F.P₀.g : ℝ) / 2 * Real.log Real.pi ≤ H := by
      have : 0 ≤ (F.P₀.g : ℝ) / 2 * Real.log Real.pi :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.pi_gt_three]))
      linarith [le_max_left (F.falt h) 0]
    refine max_le (by linarith) (max_le (by linarith) (by linarith))
  apply hC H _ hH0
  intro n' hn2 _
  obtain ⟨K'', _, _, _, _, _, h'', hbc'', hjet⟩ := hJ K F h ρ hh hρ K' x hx n' hn2
  obtain ⟨hfull'', hline⟩ := GlobalTheory.T.lattice_base_change_line_degree K K' K'' F.P₀.g h h' h'' F.lieLat x hfull hbc hbc''
  have hx'' : (fun i => algebraMap K' K'' (x i)) ≠ 0 := by
    intro e; apply hx; funext i
    have := congrFun e i
    simpa using this
  have hn' : 0 < 4 * n' := by omega
  have hslope := GlobalTheory.T.jet_slope_degree_inequality K'' F.P₀.g h'' (latBC K'' F.lieLat) _ n' _ _ hfull'' hx''
    (fun i σ _ => jetBd_pos _ _ _ _ hn' (hρpos _)) hjet
  rw [hline] at hslope
  set s := deg h' (lineLat (latBC K' F.lieLat) x)
  set T := 1 / 2 + Real.log (Nat.factorial F.P₀.g) / 2 + ((F.P₀.g : ℝ) / 2) * Real.log (4 * n') +
    F.P₀.g * cJ F.P₀.g + ((F.P₀.g : ℝ) / 2) * Real.log (2 + H)
  set large₂ := Real.log (Real.exp 1 * (4 * n') * n')
  have hterm : ∀ i ∈ Finset.range (n' + 1),
      meanLog K'' (fun σ => jetBd F.P₀.g (4 * n') i (ρ (σ.comp (algebraMap K K'')))) ≤ (i : ℝ) / 2 * large₂ + T := by
    intro i hi
    unfold meanLog
    rw [GlobalTheory.T.average_embeddings_field_extension K K'' (fun τ => Real.log (jetBd F.P₀.g (4 * n') i (ρ τ)))]
    exact GlobalTheory.T.jet_bound_log_average_le F.P₀.g K ρ H n' i hH0 hρpos hMat' (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    ← Finset.sum_div, sum_range_cast_id] at hsum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib, sum_range_cast_id] at hslope

  have hν : ((n' : ℝ) + 1) * (-H / 2 - (F.P₀.g / 4) * Real.log (2 * Real.pi)) ≤
      ((n' : ℝ) + 1) * (-F.falt h / 2 + (F.P₀.g : ℝ) / 4 * Real.log ((4 * n' : ℕ) / (2 * Real.pi))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : 0 ≤ Real.log ((4 * n' : ℕ) : ℝ) := Real.log_natCast_nonneg _
    rw [Real.log_div (by positivity) (by positivity)]
    have : 0 ≤ (F.P₀.g : ℝ) / 4 * Real.log ((4 * n' : ℕ) : ℝ) := by positivity
    have : -F.falt h / 2 ≥ -H / 2 := by linarith [le_max_left (F.falt h) 0]
    nlinarith
  have hT : T = 1 / 2 + Real.log (Nat.factorial F.P₀.g) / 2 + ((F.P₀.g : ℝ) / 2) * Real.log (4 * n') +
    F.P₀.g * cJ F.P₀.g + ((F.P₀.g : ℝ) / 2) * Real.log (2 + H) := rfl
  have e1 : (n' : ℝ) * (n' + 1) / 2 / 2 * large₂ = (n' : ℝ) * (n' + 1) / 4 * large₂ := by ring
  rw [e1] at hsum
  push_cast at hsum
  have hfin : ((n' : ℝ) + 1) * (-H / 2 - (F.P₀.g / 4) * Real.log (2 * Real.pi)) ≤
      -((n' : ℝ) * (n' + 1) / 2) * s + (n' : ℝ) * (n' + 1) / 4 * large₂ + ((n' : ℝ) + 1) * T := by
    linarith
  exact hfin
