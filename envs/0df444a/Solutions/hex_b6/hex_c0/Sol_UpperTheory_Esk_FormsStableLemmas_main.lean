-- Prove2me | solution 1 for UpperTheory.Esk.FormsStableLemmas.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:09:48.767606+00:00
-- url     : https://prove2.me/submissions/1907ea78-afd4-4b69-a80e-fccc8a425370

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_00.hex_ec.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HolomorphicOnHalfPlaneFinsetSum
import Theorems.hex_13.hex_87.Thm_UpperTheory_Esk_FormsStableLemmas_mem_M
import Theorems.hex_4b.hex_8c.Thm_UpperTheory_Esk_FormsStableLemmas_isForm_op

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FormsStableLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.FormsStableLemmas
theorem _root_.solution (k : I → ℕ) : (∀ f, f ∈ D.M k ↔ D.IsForm k f) ∧
    ∀ (ι : Type) [Fintype ι] (a : ι → Gf), D.Good a → ∀ f ∈ D.M k, Dat.Op a f ∈ D.M k := by
  refine ⟨mem_M D k, fun ι _ a ha f hf => ?_⟩
  rw [mem_M] at hf ⊢
  exact isForm_op D k a ha f hf
end UpperTheory.Esk.FormsStableLemmas
