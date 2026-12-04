-- Prove2me | solution 1 for GlobalTheory.HCXi.LeOne.base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:02:23.536682+00:00
-- url     : https://prove2.me/submissions/9acb4dd4-386b-4d46-99eb-cdfea6f4dffa

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_38.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FrameIsotropicOrthonormal
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_GramPositiveVolumeContinuous
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_21.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_BlockEmbConjTranspose
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsCompactHaarMeasure
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Definitions.hex_f0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_HalfVolumeLeviRecursionStatement
import Definitions.hex_fa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SphericalFunctionLeOne
import Theorems.hex_8e.hex_39.Thm_GlobalTheory_HCXi_LeOne_sqLen_nonneg
import Theorems.hex_c1.hex_a3.Thm_GlobalTheory_HCXi_LeOne_col_facts
import Theorems.hex_db.hex_cc.Thm_GlobalTheory_HCXi_LeOne_sq_rpow
import Theorems.hex_ce.hex_5c.Thm_GlobalTheory_HCXi_LeOne_vHalf_zero
import Theorems.hex_f8.hex_5c.Thm_GlobalTheory_HCXi_ConeOne_sqLen_nonneg
import Theorems.hex_42.hex_81.Thm_GlobalTheory_HCXi_ConeZero_sqLen_nonneg
import Theorems.hex_ab.hex_1b.Thm_GlobalTheory_HCXi_Poisson_poisson_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.LeOne
namespace GlobalTheory.HCXi.LeOne
theorem _root_.solution (k : ℕ) (μK : Measure (Mt k 0)) (hk : 1 ≤ k) (hμ : IsKMeas k 0 μK) (g : Mat k 0) (hg : g ∈ GV k 0) :
    (∫⁻ κ : Mt k 0, ENNReal.ofReal (vHalf k 0 (g * Matrix.of κ)) ^ 2 ∂μK) = 1 := by
  obtain ⟨h1, h2⟩ := col_facts k 0 hk (Fin.last 0)
  have h := GlobalTheory.HCXi.Poisson.poisson_integral k 0 μK (isoVec k 0) hk hμ h1 h2 g hg
  rw [← h]
  refine lintegral_congr fun κ => ?_
  rw [vHalf_zero, sq_rpow (sqLen_nonneg _)]
  simp
end GlobalTheory.HCXi.LeOne
