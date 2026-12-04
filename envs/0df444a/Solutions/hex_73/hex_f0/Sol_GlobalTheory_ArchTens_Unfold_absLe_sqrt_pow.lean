-- Prove2me | solution 1 for GlobalTheory.ArchTens.Unfold.absLe_sqrt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:34:00.049065+00:00
-- url     : https://prove2.me/submissions/31abeff3-5aed-4830-8be6-d39bcefecb05

import Mathlib
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_af.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlip
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_D_Pair_exp_log
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchTens GlobalTheory.ArchTens.Unfold
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj GlobalTheory.SumSize Formalism.BasicNotions
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : D7} (σ : D.what₂.LL →+* ℂ)
namespace GlobalTheory.ArchTens.Unfold
theorem _root_.solution {q : ℕ} (hq : q ≠ 0) (h : ((Real.sqrt q : ℝ) : ℂ) ∈ Set.range D.what₂.embLL) (n : ℕ) :
    AbsLe σ (((Real.sqrt q : ℝ) : ℂ) ^ n) (n * (Real.log q / 2)) ∧
      AbsLe σ (((Real.sqrt q : ℝ) : ℂ) ^ n)⁻¹ (n * (Real.log q / 2)) := by
  obtain ⟨s, hs⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have h2 : s ^ 2 = (q : D.what₂.LL) := D.what₂.embLL.injective (by
    rw [map_pow, hs, map_natCast, ← Complex.ofReal_pow, Real.sq_sqrt hq0.le, Complex.ofReal_natCast])
  have h3 : ‖σ s‖ = Real.exp (Real.log q / 2) := by
    have h4 : ‖σ s‖ ^ 2 = q := by rw [← norm_pow, ← map_pow, h2, map_natCast, Complex.norm_natCast]
    refine (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 ?_
    rw [h4, ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (Real.log q / 2) = Real.log q by push_cast; ring, Real.exp_log hq0]
  have h5 : ‖σ (s ^ n)‖ = Real.exp (n * (Real.log q / 2)) := by rw [map_pow, norm_pow, h3, Real.exp_nat_mul]
  refine ⟨⟨s ^ n, by rw [map_pow, hs], h5.le⟩, (s ^ n)⁻¹, by rw [map_inv₀, map_pow, hs], ?_⟩
  rw [map_inv₀, norm_inv, h5, ← Real.exp_neg]
  have : 0 ≤ n * (Real.log q / 2) := by have := Real.log_natCast_nonneg q; positivity
  exact Real.exp_le_exp.2 (by linarith)
end GlobalTheory.ArchTens.Unfold
