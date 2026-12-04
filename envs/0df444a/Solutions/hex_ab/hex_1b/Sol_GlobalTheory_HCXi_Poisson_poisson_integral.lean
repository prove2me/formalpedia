-- Prove2me | solution 1 for GlobalTheory.HCXi.Poisson.poisson_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:45:27.158129+00:00
-- url     : https://prove2.me/submissions/354ecc01-6b9b-416f-abe0-70bfe9e69bea

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasure
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasurePosRank
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_9a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryOfGramEq
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Theorems.hex_a3.hex_c4.Thm_GlobalTheory_HCXi_Poisson_core
import Theorems.hex_4b.hex_ad.Thm_GlobalTheory_HCXi_ConeZero_exists_coneMeasure
import Theorems.hex_2c.hex_dc.Thm_GlobalTheory_HCXi_exists_cone_measure_pos_rank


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
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.Poisson
namespace GlobalTheory.HCXi.Poisson
theorem _root_.solution : ∀ (k r : ℕ) (μK : Measure (Mt k r)) (x : Fin (2 * r + k + 1) → ℂ), 1 ≤ k → IsKMeas k r μK → herm (Hpk k r) x x = 0 → sqLen x = 1 → ∀ g ∈ GV k r, (∫⁻ κ : Mt k r, ENNReal.ofReal (sqLen ((g * Matrix.of κ) *ᵥ x) ^ (-((2 * r + k : ℕ) : ℝ))) ∂μK) = 1 := by
  intro k r μK x hk hK hx0 hx1 g hg
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain ⟨m, hs, hae, hhom, h0, htop, hinv⟩ := GlobalTheory.HCXi.ConeZero.exists_coneMeasure k hk
    exact core k 0 μK x hK hx0 hx1 g hg m _ hae hhom h0 htop hinv
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨m, hs, hae, hhom, h0, htop, hinv⟩ := GlobalTheory.HCXi.exists_cone_measure_pos_rank k r'
    exact core k _ μK x hK hx0 hx1 g hg m _ hae hhom h0 htop hinv
end GlobalTheory.HCXi.Poisson
