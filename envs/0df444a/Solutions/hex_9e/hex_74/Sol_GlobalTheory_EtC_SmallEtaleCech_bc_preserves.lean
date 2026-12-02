-- Prove2me | solution 1 for GlobalTheory.EtC.SmallEtaleCech.bc_preserves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:47:09.604584+00:00
-- url     : https://prove2.me/submissions/61ec1882-d49f-4140-90af-55000dfce663

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_98.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechConerveChainsQuasiIsoOfLocallySurjectiveStatement
import Definitions.hex_df.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallySurjectiveEtaleSectionBaseChange
import Definitions.hex_9d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEtaleCechNerveResolutionOfSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.SmallEtaleCech
namespace GlobalTheory.EtC.SmallEtaleCech
theorem _root_.solution {E : Spc} {S : Scheme.{0}} (p : E ⟶ sch.obj S) (J : Type) [SmallCategory J] [IsConnected J]
    [FinCategory J] : PreservesLimitsOfShape J (bc p) := by
  have : PreservesLimitsOfShape J (Over.post sch ⋙ Over.pullback p ⋙ Over.forget E : Over S ⥤ _) := inferInstance
  exact preservesLimitsOfShape_of_natIso (bcIso p).symm
end GlobalTheory.EtC.SmallEtaleCech
