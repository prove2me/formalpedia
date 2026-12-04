-- Prove2me | solution 1 for GlobalTheory.LKDef.Regroup.mkPair_rel_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:47:29.848616+00:00
-- url     : https://prove2.me/submissions/d2d01b27-9091-422e-a31b-dfc5bba50cc3

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.Regroup
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
namespace GlobalTheory.LKDef.Regroup
theorem _root_.solution (B : DForm G) (w z w' : GlobalTheory.LKCx.grp G B.β) (hw : z * w * z⁻¹ = w') (h h') :
    (mkPair B w h).Rel (mkPair B w' h') := by
  subst hw
  have hz := z.2.1
  have hs : (0 : ℚ) < (z.1.2 : ℚ) := z.2.2
  refine ⟨z.1.1, ((z.1.2 : ℚ))⁻¹, inv_pos.mpr hs, ?_, ?_⟩
  · show (B.β : G.C) = algebraMap ℚ G.C ((z.1.2 : ℚ))⁻¹ * ((z.1.1 : G.C) * B.β * sh G (z.1.1 : G.C))
    rw [hz, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs.ne', map_one, one_mul]
  · rfl
end GlobalTheory.LKDef.Regroup
