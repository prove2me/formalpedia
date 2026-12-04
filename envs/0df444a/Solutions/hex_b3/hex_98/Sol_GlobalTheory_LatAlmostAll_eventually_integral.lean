-- Prove2me | solution 1 for GlobalTheory.LatAlmostAll.eventually_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:13:45.000611+00:00
-- url     : https://prove2.me/submissions/235a6f41-a3ae-4b5a-9532-60dfe9f1192c

import Mathlib
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_2b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNonzeroIntSmulMemOfIsLattice
import Definitions.hex_91.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetAdelicUnitaryPreservesLatticeAlmostA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.InertSph Matrix Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LatAlmostAll
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.LatAlmostAll
theorem _root_.solution (a : AF F) : ∀ᶠ v : Pl F in cofinite, evFin F v a ∈ v.adicCompletionIntegers F :=
  a.2.2
end GlobalTheory.LatAlmostAll
