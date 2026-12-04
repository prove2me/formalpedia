-- Prove2me | solution 2 for GlobalTheory.RelDetIdeal.gen_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:52.462371+00:00
-- url     : https://prove2.me/submissions/4f921ea6-028b-4c1a-88ca-5e2bd9cc7d15

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_d4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetIdNormOneMul
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_4e.hex_be.Thm_GlobalTheory_CharValCompare_mem_localization_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.RelDetIdeal
open GlobalTheory.CharValCompare GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
omit [StarRing E]
namespace GlobalTheory.RelDetIdeal
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : Gen P (1 : Submodule (𝓞 E) E) 1 :=
  ⟨one_ne_zero, fun x => by rw [mem_localization_one, intAt_iff, map_one]⟩
end GlobalTheory.RelDetIdeal
