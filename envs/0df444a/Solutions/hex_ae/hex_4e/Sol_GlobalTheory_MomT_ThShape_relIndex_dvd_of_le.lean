-- Prove2me | solution 1 for GlobalTheory.MomT.ThShape.relIndex_dvd_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:35:14.45272+00:00
-- url     : https://prove2.me/submissions/c8dd0c69-6d39-4f35-a538-02d67f15923d

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ThShape
variable {H V : Type} [AddCommGroup H] [AddCommGroup V]
namespace GlobalTheory.MomT.ThShape
theorem _root_.solution (B K L : AddSubgroup H) (h : K ≤ L) : B.relIndex K ∣ B.relIndex L := by
  rw [← AddSubgroup.relIndex_sup_left K B, ← AddSubgroup.relIndex_sup_left L B]
  exact Dvd.intro _ (AddSubgroup.relIndex_mul_relIndex B (B ⊔ K) (B ⊔ L) le_sup_left (sup_le_sup_left h B))
end GlobalTheory.MomT.ThShape
