-- Prove2me | solution 1 for GlobalTheory.HCXi.Poisson.mulVec_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:04:43.256466+00:00
-- url     : https://prove2.me/submissions/a37cd404-09b8-43a5-bb31-1b460b48a855

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasure
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasurePosRank
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_9a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryOfGramEq
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Theorems.hex_2a.hex_6b.Thm_GlobalTheory_HCXi_KGroup_kset_facts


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
theorem _root_.solution {k r : ℕ} {a : Mat k r} (ha : a ∈ GV k r) {y : Fin (2 * r + k + 1) → ℂ}
    (hy : y ≠ 0) : a *ᵥ y ≠ 0 := by
  intro h
  have ha' : aᴴ * Hpk k r * a = Hpk k r := ha
  have hH : (Hpk k r)ᴴ * Hpk k r = 1 := (GlobalTheory.HCXi.KGroup.kset_facts k r).2.2.1.2
  apply hy
  calc y = ((Hpk k r)ᴴ * (aᴴ * Hpk k r * a)) *ᵥ y := by rw [ha', hH, Matrix.one_mulVec]
    _ = ((Hpk k r)ᴴ * (aᴴ * Hpk k r)) *ᵥ (a *ᵥ y) := by
        rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mulVec_zero]
end GlobalTheory.HCXi.Poisson
