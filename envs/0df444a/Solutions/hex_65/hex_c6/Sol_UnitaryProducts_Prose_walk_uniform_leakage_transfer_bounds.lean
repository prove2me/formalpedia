-- Prove2me | solution 1 for UnitaryProducts.Prose.walk_uniform_leakage_transfer_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:33.60215+00:00
-- url     : https://prove2.me/submissions/77825c43-8afb-4ab0-885a-3140bb2e4dd0

module
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Units
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_fe.hex_cf.Def_UnitaryProducts_Prose_UnitTransfer
public import Theorems.hex_3d.hex_2c.Thm_UnitaryProducts_PaperProof_prop_transfer
public import Theorems.hex_88.hex_1f.Thm_UnitaryProducts_PaperProof_unified_products_walk
public import Theorems.hex_96.hex_5a.Thm_UnitaryProducts_commute_evol_right
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution [NeZero d] (a : ℝ → ℝ) (θ : ℝ)
    (hθ : 0 < θ) (W : ℝ → 𝕄)
    (ha : ContinuousOn a (Icc (0 : ℝ) 1)) (hunit : (walk W 1).1)
    (harc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
      ∃ α ∈ Icc (a s) (a s + (2 * π - θ)), z = Complex.exp (-I * (α : ℂ)))
    (hc : ContDiffOn ℝ 2 W (Icc (0 : ℝ) 1))
    (H : ℝ → 𝕄) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hlog : ∀ s ∈ Icc (0 : ℝ) 1, evol (H s) 1 = W s)
    (hwindow : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      ∀ i, (hH s hs).eigenvalues i ∈ Icc (a s) (a s + (2 * π - θ))) :
    let w := 2 * π - θ
    let Wd := derivWithin W (Icc (0 : ℝ) 1)
    let Wdd := derivWithin Wd (Icc (0 : ℝ) 1)
    let c₀ := frameBound w - frameBound (w / 2) / 2
    ∀ T : ℕ, 1 ≤ T → ∀ U : ℝ → 𝕄, IsEvolution (fun t ↦ H (t / T)) U 0 T →
      ∀ P Q : 𝕄, IsStarProjection P → IsStarProjection Q →
        Commute P (H 0) → Commute Q (H 1) →
        |‖(1 - Q) * (walk W T).2 * P‖ - ‖(1 - Q) * U T * P‖| ≤
          (1 / T) * (c₀ * walkLogSlope w * (‖Wd 0‖ + ‖Wd 1‖) +
            (1 / 24 + frameBound w) * walkLogSlope w * unitSupNorm Wdd +
            PaperProof.walk_square w * unitSupNorm Wd ^ 2) := by
  intro w Wd Wdd c₀ T hT U hU P Q hP hQ hPc hQc
  have hw : 2 * π - θ < 2 * π := by linarith
  have hb := PaperProof.unified_products_walk (by omega : 0 < T) a hw W ha hunit harc hc
    H hH hlog hwindow U hU
  have hl := PaperProof.prop_transfer (U := U T) (W := (walk W T).2)
    hP hQ hP hQ
    (evol_mem_unitary (hH 1 ⟨zero_le_one, le_rfl⟩) (1 / 2))
    (evol_mem_unitary (hH 0 ⟨le_rfl, zero_le_one⟩) (-(1 / 2)))
    (commute_evol_right hQc (1 / 2)).symm
    (commute_evol_right hPc (-(1 / 2))).symm
  simp only [sub_self, norm_zero, add_zero, mul_zero] at hl
  exact hl.trans (by
    simpa only [w, Wd, Wdd, c₀, PaperProof.walk_square, PaperProof.uniform_c0,
      PaperProof.uniform_c1] using hb)
end UnitaryProducts.Prose
