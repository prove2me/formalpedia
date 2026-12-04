-- Prove2me | solution 1 for UpperTheory.V.Loc.tiedP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:45:45.354588+00:00
-- url     : https://prove2.me/submissions/d9143f24-77ed-4102-bdfd-901447921318

import Mathlib
import Definitions.hex_b5.hex_47.Def_ReciprocityTheory_GaloisValuations_ContinuousConstSMulQuotient
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_85.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteCohomology
import Theorems.hex_95.hex_95.Thm_GlobalTheory_MemLoc_exists_locPrime_tied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module
variable (l : ℕ) [Fact l.Prime]
namespace UpperTheory.V.Loc
theorem _root_.solution : Nonempty (LocTied l (PP l) (AIP l)) := (GlobalTheory.MemLoc.exists_locPrime_tied l).choose_spec.choose_spec
end UpperTheory.V.Loc
