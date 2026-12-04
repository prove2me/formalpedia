-- Prove2me | solution 1 for GlobalTheory.BCT.toSub_cLoc_continuous_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:53:23.043126+00:00
-- url     : https://prove2.me/submissions/aa1a083b-120f-45e7-9a7b-182417be5936

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_fd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUnStatement
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryLocalComponentToLocalUnitaryGro
import Theorems.hex_63.hex_ed.Thm_GlobalTheory_BCT_cLoc_fin_continuous
import Theorems.hex_a5.hex_8f.Thm_GlobalTheory_BCT_continuous_toSub
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT
namespace GlobalTheory.BCT
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (w : Pl E)
    (hmem : ∀ x : finU E n, cLoc w (x : UA E n) ∈ UL n w) :
    Continuous (fun x : finU E n => toSub (UL n w) (cLoc w (x : UA E n))) :=
  continuous_toSub _ (cLoc_fin_continuous w) hmem
end GlobalTheory.BCT
