-- Prove2me | solution 1 for GlobalTheory.BesselNilp.pat_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:53:39.312129+00:00
-- url     : https://prove2.me/submissions/192f47e2-233c-4f8b-b957-aa087aa2cc06

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_48.hex_76.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExpMemUnipotentAndHasDerivAtCharacterStatement
import Definitions.hex_f9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrechetContinuousContinuousOnOrbitHasDerivAtStatement
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
import Definitions.hex_cb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselLieTriangularVanishing
import Theorems.hex_be.hex_b7.Thm_GlobalTheory_BesselNilp_H_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselNilp
variable {k r : ℕ}
namespace GlobalTheory.BesselNilp
theorem _root_.solution {Y : Mx k r} (hY : Pat Y) : Pat (Formalism.QuantumDeterminants.Hpk k r * Yᴴ * Formalism.QuantumDeterminants.Hpk k r) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : Formalism.QuantumDeterminants.Hpk k r b j = 0
  · rw [hb, mul_zero]
  rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
  intro a _
  by_cases ha : Formalism.QuantumDeterminants.Hpk k r i a = 0
  · rw [ha, zero_mul]
  have h1 := H_ne ha
  have h2 := H_ne hb
  have : Y b a = 0 := by
    apply hY
    rw [Fin.lt_def] at hij ⊢
    omega
  rw [conjTranspose_apply, this, star_zero, mul_zero]
end GlobalTheory.BesselNilp
