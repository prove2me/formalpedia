-- Prove2me | solution 1 for GlobalTheory.HoweR.Cyc.genSub_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:49:35.714019+00:00
-- url     : https://prove2.me/submissions/0e175448-e07a-456a-8477-92624c317f9a

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModule
import Definitions.hex_1e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointShapeGenerated
import Definitions.hex_36.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoinvTopOrRat
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_19.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHighestWeightLiftModStableSubspaceStatement
import Definitions.hex_de.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionIsLocallyBlockUnitaryStatement
import Definitions.hex_48.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightLeSpanSupFockCoinvariantsStatement
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantsHighestWeightCyclicMultiplicityOne
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
noncomputable section
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.Cyc
namespace GlobalTheory.HoweR.Cyc
theorem _root_.solution {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V)
    (T : Set V) (Z : Mat p q) (y : V) (hy : y ∈ genSub act T) : act Z y ∈ genSub act T := by
  unfold genSub at hy ⊢
  rw [Submodule.mem_sInf] at hy ⊢
  intro N hN
  exact hN.2 Z y (hy N hN)
end GlobalTheory.HoweR.Cyc
