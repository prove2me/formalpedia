-- Prove2me | solution 1 for GlobalTheory.GalOfCusp.isConjDualBy_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:49:28.379819+00:00
-- url     : https://prove2.me/submissions/a21250b2-865c-4e11-b377-3eed06f51d8e

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryHeckeBaseChange
open scoped TensorProduct Topology HeckeCharacterZeroLocus.ThmBIn
open GlobalTheory GlobalTheory.GalOfCusp
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable {E} {a : ℕ}
namespace GlobalTheory.GalOfCusp
theorem _root_.solution (π : CuspSub E a) : IsConjDualBy π 1 ↔ π.IsCsd := by
  rw [IsConjDualBy, inv_one, CuspSub.twist_one, CuspSub.IsCsd]
end GlobalTheory.GalOfCusp
