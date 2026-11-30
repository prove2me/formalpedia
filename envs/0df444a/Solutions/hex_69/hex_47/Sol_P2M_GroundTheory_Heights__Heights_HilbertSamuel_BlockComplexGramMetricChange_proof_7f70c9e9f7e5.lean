-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_proof_7f70c9e9f7e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:41:43.746425+00:00
-- url     : https://prove2.me/submissions/f82c1005-dfce-4bd1-9207-0e605d28598d

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockComplexGramMetricChange
import Definitions.hex_51.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMetricPair
import Definitions.hex_5c.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionFormsIndependent
import Definitions.hex_da.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionDegree
import Definitions.hex_0b.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockComplexGramMetricChange
import Theorems.hex_a9.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_eval_torus_5b6854e4870d
import Theorems.hex_ce.hex_90.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_isMultiHomog_mapQ_7b81e388870f
import Theorems.hex_73.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_isMultiHomog_mapC_1aa1c2c03cf2
import Theorems.hex_44.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_h_torus_d809d50b21c7
import Theorems.hex_3f.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_blockPt_mem_33e1ce0edfdb
import Theorems.hex_4b.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_pair_torus_900d12d5f8d0
import Theorems.hex_5e.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_continuous_diff_fa5ddcc21820
import Theorems.hex_1f.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_eventually_pow_le_cdc7aa21d69d
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_39.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockPt_mem_f2a69c99b67e
import Theorems.hex_46.hex_89.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_exists_isSecBasisM_899b752e75dc
import Theorems.hex_72.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_finrank_secM_0547973c8109
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Filter
  Asymptotics
open scoped ComplexConjugate Topology
noncomputable section
set_option linter.unusedSectionVars false
open BlockComplexGramMetricChange
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BlockComplexGramMetricChange
theorem _root_.solution (hMC : MetricChange.Statement)
    (hPair : BlockResolutionMetricPair.Statement) (hInd : BlockResolutionFormsIndependent.Statement)
    (hDeg : BlockResolutionDegree.Statement) : BlockComplexGramMetricChange.Statement := by
  classical
  intro D K _ _ ι _ Ω _ _ d A' P0' hdeg hc hle hp
  obtain ⟨A, L, W₀, W₁, dV, σ, -, hW₀, hW₁, hμ, hsec, hval, hdens⟩ := hPair D K ι Ω d A' P0' hdeg hle hp
  choose c hc0 hσ hφ₀ hφ₁ using hval

  have hex : ∀ n, ∃ q : (Σ r : ℕ, Fin r → MvPolynomial (Σ k, ι k) ℚ), IsSecBasisM d.y d.k₀ n q.2 :=
    fun n => SupBoundCount.exists_isSecBasisM d.y d.k₀ n
  let p : ℕ → (Σ r : ℕ, Fin r → MvPolynomial (Σ k, ι k) ℚ) := fun n => (hex n).choose
  have hp' : ∀ n, IsSecBasisM d.y d.k₀ n (p n).2 := fun n => (hex n).choose_spec
  have hhom : ∀ n k, IsMultiHomog ((p n).2 k) (blockDeg d.k₀ n) := fun n k => by
    obtain ⟨f, hf, hfe⟩ := (hp' n).1 k
    rw [hfe]
    exact isMultiHomog_mapQ hf
  let v : ∀ n, Fin (p n).1 → Fin A.n → d.R.X → ℂ := fun n k => σ n ((p n).2 k)
  have hli : ∀ n, LinearIndependent ℂ (v n) := by
    intro n
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g = 0 := hInd D K ι Ω d n _ (p n).2 (hp' n) g fun y => by
      have h := congrFun (congrFun hg (chartIdx A y)) y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        hσ y n _ (hhom n _), eval_torus (isMultiHomog_mapC (hhom n _))] at h
      have hcn : c y d.k₀ ^ n ≠ 0 := pow_ne_zero _ (hc0 y d.k₀)
      apply (mul_right_inj' hcn).1
      rw [mul_zero, Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    intro k
    rw [h0]
    rfl
  let V : ℕ → Submodule ℂ (Fin A.n → d.R.X → ℂ) := fun n => Submodule.span ℂ (Set.range (v n))
  have : ∀ n, FiniteDimensional ℂ (V n) := fun n => FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hrank : ∀ n, Module.finrank ℂ (V n) = (p n).1 := fun n =>
    (finrank_span_eq_card (hli n)).trans (Fintype.card_fin _)
  let eB : ∀ n, Module.Basis (Fin (Module.finrank ℂ (V n))) ℂ (V n) := fun n =>
    (Module.Basis.span (hli n)).reindex (finCongr (hrank n).symm)

  have hgram : ∀ (W : Weight L) (B : HermLine ι), B.a = unitDeg d.k₀ →
      (∀ y, W.φ (chartIdx A y) y = 2 * Real.log (B.h (fun q => c y q.1 * blockPt d y q))) → ∀ n,
      chiGram W dV n (fun a => ((eB n a : V n) : Fin A.n → d.R.X → ℂ)) =
        -(1 / 2) * Real.log (Matrix.det (fun k l => ∫ y, pairValH B n ((p n).2 k) ((p n).2 l) (blockPt d y) ∂d.dV :
          Matrix (Fin (p n).1) (Fin (p n).1) ℂ)).re := by
    intro W B hB hW n
    have he : (fun a => ((eB n a : V n) : Fin A.n → d.R.X → ℂ)) =
        fun a => v n ((finCongr (hrank n).symm).symm a) := by
      funext a
      simp only [eB, Module.Basis.reindex_apply, Module.Basis.span_apply]
    have hsub : gram W dV n (fun a => v n ((finCongr (hrank n).symm).symm a)) =
        (gram W dV n (v n)).submatrix (finCongr (hrank n).symm).symm (finCongr (hrank n).symm).symm := by
      ext a a'
      rfl
    have hg : gram W dV n (v n) = fun k l => ∫ y, pairValH B n ((p n).2 k) ((p n).2 l) (blockPt d y) ∂d.dV := by
      ext k l
      simp only [gram, Matrix.of_apply, hμ, v]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [hσ y n _ (hhom n k), hσ y n _ (hhom n l), hW y]
      exact pair_torus B hB (blockPt_mem d y) (hc0 y) (hhom n k) (hhom n l)
    rw [chiGram, he, hsub, Matrix.det_submatrix_equiv_self, hg]
  have hC₀ : ∀ n, blockCChi d n = -(1 / 2) * Real.log (Matrix.det (fun k l =>
      ∫ y, pairValH d.A n ((p n).2 k) ((p n).2 l) (blockPt d y) ∂d.dV :
        Matrix (Fin (p n).1) (Fin (p n).1) ℂ)).re := fun n => by
    rw [blockCChi, dif_pos (hex n)]
    rfl
  have hC₁ : ∀ n, blockCChi (d.withMetric A' P0' hdeg hc hle hp) n = -(1 / 2) * Real.log (Matrix.det (fun k l =>
      ∫ y, pairValH A' n ((p n).2 k) ((p n).2 l) (blockPt d y) ∂d.dV :
        Matrix (Fin (p n).1) (Fin (p n).1) ℂ)).re := fun n => by
    rw [blockCChi, dif_pos (show ∃ q : (Σ r : ℕ, Fin r → MvPolynomial (Σ k, ι k) ℚ),
      IsSecBasisM (d.withMetric A' P0' hdeg hc hle hp).y (d.withMetric A' P0' hdeg hc hle hp).k₀ n q.2 from hex n)]
    rfl

  have hdim : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ y, bergmanDens (W₀.lerp W₁ t) dV y ∂dV.μ - ε) * (n : ℝ) ^ D ≤ Module.finrank ℂ (V n) := by
    intro t ht ε hε
    obtain ⟨C, hr⟩ := hDeg D K ι Ω d d.A A' d.deg hdeg d.semipos.1 hp.1 t ht
    have hI := hdens t ht (fun _ => 1) continuous_const
    simp only [one_mul] at hI
    rw [hI]
    filter_upwards [eventually_pow_le C ε hε d.one_le] with n hn
    rw [hrank n, ← SupBoundCount.finrank_secM (hp' n)]
    have h := (abs_le.1 (hr n)).1
    set δ := mInt d.R.A (fun _ => blockInterpPot d d.A A' t) fun _ => 1
    have e1 : (δ / (D.factorial : ℝ) - ε) * (n : ℝ) ^ D =
        δ * (n : ℝ) ^ D / (D.factorial : ℝ) - ε * (n : ℝ) ^ D := by ring
    rw [e1]
    linarith
  have hVle : ∀ n, V n ≤ L.sections n := fun n =>
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hsec n _ (hhom n k))
  have hM := hMC A L W₀ W₁ dV hW₀ hW₁ V hVle hdim eB

  have hdiff : ∀ y, Weight.diff W₁ W₀ y = 2 * Real.log (A'.h (blockPt d y) / d.A.h (blockPt d y)) := by
    intro y
    have hz := blockPt_mem d y
    have hcn : ‖c y d.k₀‖ ≠ 0 := norm_ne_zero_iff.2 (hc0 y d.k₀)
    rw [Weight.diff, hφ₁ y, hφ₀ y, h_torus A' hdeg _ (hc0 y), h_torus d.A d.deg _ (hc0 y),
      Real.log_mul hcn (A'.pos _ hz).ne', Real.log_mul hcn (d.A.pos _ hz).ne',
      Real.log_div (A'.pos _ hz).ne' (d.A.pos _ hz).ne']
    ring
  have hcont : Continuous fun y => Real.log (A'.h (blockPt d y) / d.A.h (blockPt d y)) := by
    have h : (fun y => Real.log (A'.h (blockPt d y) / d.A.h (blockPt d y))) =
        fun y => Weight.diff W₁ W₀ y / 2 := by
      funext y
      rw [hdiff]
      ring
    rw [h]
    exact (continuous_diff W₁ W₀).div_const 2
  have hK : ∫ t in (0 : ℝ)..1, ∫ y, Weight.diff W₁ W₀ y * bergmanDens (W₀.lerp W₁ t) dV y ∂dV.μ =
      2 / (D.factorial : ℝ) * blockMetricInt d A' := by
    rw [blockMetricInt, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [hdiff]
    have h := hdens t ht _ hcont
    simp only [mul_assoc]
    rw [integral_const_mul, h]
    ring

  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [hM ε hε] with n hn
  rw [hgram W₁ A' hdeg hφ₁ n, hgram W₀ d.A d.deg hφ₀ n, hK] at hn
  rw [hC₁ n, hC₀ n, Real.norm_eq_abs, Real.norm_eq_abs, pw,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (D + 1))]
  have e2 : (n : ℝ) ^ (D + 1) / 2 * (2 / (D.factorial : ℝ) * blockMetricInt d A') =
      (n : ℝ) ^ (D + 1) / (D.factorial : ℝ) * blockMetricInt d A' := by ring
  rw [e2] at hn
  exact hn
end BlockComplexGramMetricChange
end GroundTheory.Heights₂.Heights.HilbertSamuel
