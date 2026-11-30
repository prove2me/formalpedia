-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoeffBound.radius_sq_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:03:18.208132+00:00
-- url     : https://prove2.me/submissions/d2feea22-8ced-46e7-9c15-767ee0682b62

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_42.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormPowLeOfEigenvaluesLt
import Definitions.hex_ee.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactKm
import Definitions.hex_26.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorExists
import Definitions.hex_90.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorsCommuteOnFixed
import Definitions.hex_61.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCoweightAntitonePairingSum
import Definitions.hex_fb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCoweightAdditiveFundamental
import Definitions.hex_40.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientHeckeDecay
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoeffBound
namespace GlobalTheory.CompanionTheory.CoeffBound
theorem _root_.solution {q ρ : ℝ} (hq : 0 < q) (a : ℕ) (h0 : 0 ≤ ρ)
    (h : ρ < q ^ (-((a : ℝ) / 2))) : q ^ a * ρ ^ 2 < 1 := by
  have h1 : ρ ^ 2 < (q ^ (-((a : ℝ) / 2))) ^ 2 := pow_lt_pow_left₀ h h0 (by norm_num)
  have h2 : (q ^ (-((a : ℝ) / 2))) ^ 2 = (q ^ a)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_natCast q a, ← Real.rpow_neg hq.le]
    congr 1
    push_cast
    ring
  rw [h2] at h1
  have h3 : 0 < q ^ a := pow_pos hq a
  calc q ^ a * ρ ^ 2 < q ^ a * (q ^ a)⁻¹ := mul_lt_mul_of_pos_left h1 h3
    _ = 1 := mul_inv_cancel₀ h3.ne'
end GlobalTheory.CompanionTheory.CoeffBound
