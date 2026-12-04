-- Prove2me | solution 1 for GlobalTheory.GLp.OneLabel.red_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:18:36.973145+00:00
-- url     : https://prove2.me/submissions/2a620ab0-ffec-4293-bd7d-827c13919239

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_f6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariantStatement
import Definitions.hex_f6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CartanDecomposition
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducible
import Theorems.hex_77.hex_9d.Thm_GlobalTheory_GLp_OneLabel_exists_lift
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.OneLabel
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
namespace GlobalTheory.GLp.OneLabel
theorem _root_.solution : Function.Surjective (red g n) := fun x => (exists_lift x).imp fun _ h => h.1
end GlobalTheory.GLp.OneLabel
