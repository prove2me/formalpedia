-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspTransfer.norm_toCusp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:25.302611+00:00
-- url     : https://prove2.me/submissions/681ba98f-ab56-4606-94b0-f66f95561798

import Mathlib
import Definitions.hex_f4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousResQ
import Definitions.hex_12.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureNormOneProductStatement
import Definitions.hex_47.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainSplitCentreProductStatement
import Definitions.hex_78.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSplitCentreInvariantStatement
import Definitions.hex_e8.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalRestrictMemCuspidalL2Statement
import Definitions.hex_13.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSupportSplitCentreFactorStatement
import Definitions.hex_a3.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalL2NormOneIsometry
import Theorems.hex_b8.hex_5d.Thm_GlobalTheory_CompanionTheory_CuspTransfer_lintegral_resQ
import Theorems.hex_07.hex_ff.Thm_GlobalTheory_CompanionTheory_CuspTransfer_sq_norm_toLp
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspTransfer
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {ν : Measure (normOneGL E a)} [ν.IsHaarMeasure]
theorem solution (ha : 0 < a) (c : ENNReal)
    (hmap : Measure.map (fun p : normOneGL E a × ℝ => splitCentre E a p.2 * (p.1 : GA E a)) (ν.prod volume) = c • μ)
    (hm : ∀ φ : cuspidalL2Functions μ, MemLp (resQ φ.1) 2 (RightCosetSpace.quotientMeasure (rationalGLOne E a) ν))
    (φ : cuspidalL2Functions μ) : ‖toCusp hm φ‖ = Real.sqrt c.toReal * ‖toL2cusp μ φ‖ := by
  have h3 : ‖toCusp hm φ‖ ^ 2 = c.toReal * ‖toL2cusp μ φ‖ ^ 2 := by
    have h4 := lintegral_resQ ha μ ν c hmap φ.1 φ.2.1.1 φ.2.1.2.1 φ.2.1.2.2.1
    rw [← sq_norm_toLp (hm φ), ← sq_norm_toLp φ.2.2.2] at h4
    have h5 := congrArg ENNReal.toReal h4
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h5
    exact h5
  rw [← Real.sqrt_sq (norm_nonneg (toCusp hm φ)), h3, Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq (norm_nonneg _)]
