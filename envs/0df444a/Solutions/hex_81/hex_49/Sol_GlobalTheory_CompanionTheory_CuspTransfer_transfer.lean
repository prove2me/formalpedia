-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspTransfer.transfer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:15.504408+00:00
-- url     : https://prove2.me/submissions/f47b854e-3724-4bdf-ad01-f038bca200f2

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_47.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainSplitCentreProductStatement
import Definitions.hex_78.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSplitCentreInvariantStatement
import Definitions.hex_e8.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalRestrictMemCuspidalL2Statement
import Definitions.hex_13.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportSplitCentreFactorStatement
import Definitions.hex_a3.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalL2NormOneIsometry
import Theorems.hex_38.hex_e0.Thm_GlobalTheory_CompanionTheory_CuspTransfer_comp_repOp_eq
import Theorems.hex_62.hex_06.Thm_GlobalTheory_CompanionTheory_CuspTransfer_exists_transfer_op
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_T_compact_support_split_centre_factor
import Theorems.hex_6f.hex_cb.Thm_GlobalTheory_T_haar_measure_norm_one_product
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
open NumberField MeasureTheory Topology GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 0 < a →
    ∀ (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (ν : Measure (GroundTheory.Automorphic.Reduction.normOneGL E a)) [ν.IsHaarMeasure],
      ∃ (Φ : L2cusp μ →L[ℂ] GroundTheory.Automorphic.CuspidalSpectrum.cuspidalL2 ν) (c : ℝ), 0 < c ∧ (∀ F, ‖Φ F‖ = c * ‖F‖) ∧
        ∀ f : GA E a → ℂ, Continuous f → HasCompactSupport f →
          ∃ f₁ : CompactlySupportedContinuousMap (GroundTheory.Automorphic.Reduction.normOneGL E a) ℂ,
            Φ ∘L repOp (Rcusp μ) μ f = (GroundTheory.Automorphic.CuspidalSpectrum.cuspRep ν).integrated ν
              (GroundTheory.Automorphic.UnitaryRep.ccToL1 ν f₁) ∘L Φ := by
  exact fun E _ _ _ a ha μ _ _ ν _ =>
  (GlobalTheory.T.haar_measure_norm_one_product E a ha μ ν).elim fun c h =>
    (exists_transfer_op ha c h.2.1 h.2.2).elim fun Φ h' =>
      ⟨Φ, Real.sqrt c.toReal, Real.sqrt_pos.2 (ENNReal.toReal_pos h.1 h.2.1), h'.1, fun f hf hfc =>
        (GlobalTheory.T.compact_support_split_centre_factor E a ha μ ν c h.1 h.2.1 h.2.2 f hf hfc).elim fun f₁ h₁ =>
          ⟨f₁, comp_repOp_eq Φ h'.2 hf hfc f₁ fun K _ _ _ W => h₁ K W⟩⟩
