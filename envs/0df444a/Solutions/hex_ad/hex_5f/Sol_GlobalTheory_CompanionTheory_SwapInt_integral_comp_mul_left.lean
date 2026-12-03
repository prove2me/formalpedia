-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapInt.integral_comp_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:32:12.517438+00:00
-- url     : https://prove2.me/submissions/7ddbf5d7-9311-463d-98e2-4ee6f9a6a993

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCompactSecondCountable
import Definitions.hex_10.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctional
import Theorems.hex_06.hex_5b.Thm_GlobalTheory_CompanionTheory_SwapInt_map_mul_left_eq
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d1.hex_d3.Thm_GlobalTheory_LineUMod_distribHaarChar_eq
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_SwapRoot_ordL_inv__22712c54635d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot MeasureTheory
open GlobalTheory.BorelUMod GlobalTheory.BorelUMod.UpLatIndex GlobalTheory.LineUMod
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapInt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable [CompleteSpace L] [LocallyCompactSpace L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.CompanionTheory.SwapInt
theorem _root_.solution (h : IsUnramInv ϖ σ q) (μ : Measure L) [μ.IsAddHaarMeasure] [μ.Regular]
    (F : L → ℂ) {c : L} (hc : c ≠ 0) :
    ∫ x, F (c * x) ∂μ = (q : ℂ) ^ (2 * ordL c) * ∫ x, F x ∂μ := by
  have hq : (q : ℝ) ≠ 0 := by
    have := h.2.2.2.2.2.1
    exact_mod_cast (by omega : q ≠ 0)
  have h1 := (Homeomorph.mulLeft₀ c hc).measurableEmbedding.integral_map (μ := μ) F
  have e : ⇑(Homeomorph.mulLeft₀ c hc) = fun x => c * x := rfl
  rw [e] at h1
  rw [← h1, map_mul_left_eq h μ hc, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]
  have h2 := distribHaarChar_eq h (Units.mk0 c hc)⁻¹
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, ordL_inv' hc] at h2
  rw [h2, Complex.ofReal_zpow, Complex.ofReal_natCast]
  congr 2
  ring
end GlobalTheory.CompanionTheory.SwapInt
