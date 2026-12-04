-- Prove2me | solution 1 for GlobalTheory.SchurExtCpt.continuous_adOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:23.330564+00:00
-- url     : https://prove2.me/submissions/0aad731b-6aec-4732-94f9-403790ed6e95

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_eb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionCompactSupportModuloUnipotent
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExtCpt
open Matrix
variable {E : Type} [Field E] [NumberField E] {m r : ℕ}
variable [IsTotallyComplex E]
namespace GlobalTheory.SchurExtCpt
theorem _root_.solution : Continuous (adOf (E := E) (m := m) (r := r)) := by
  refine continuous_matrix fun i j => ?_
  exact ((continuous_infEq E).comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).prodMk
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
end GlobalTheory.SchurExtCpt
