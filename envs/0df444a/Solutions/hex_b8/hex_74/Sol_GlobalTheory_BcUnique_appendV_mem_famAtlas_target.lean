-- Prove2me | solution 1 for GlobalTheory.BcUnique.appendV_mem_famAtlas_target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:30:17.34461+00:00
-- url     : https://prove2.me/submissions/66e884f2-a78c-420f-9774-8d9de7dbcea7

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Theorems.hex_59.hex_d4.Thm_GlobalTheory_BcUnique_mem_famAtlas_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.BcUnique
open GlobalTheory.CxForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) (j : A.ι) (k : sphere.ι)
namespace GlobalTheory.BcUnique
theorem _root_.solution (v : V n) (s : V 1) : appendV n 1 (v, s) ∈ ((famAtlas A).e (j, k)).target ↔
    v ∈ (A.e j).target ∧ s ∈ (sphere.e k).target := by
  rw [mem_famAtlas_target, ContinuousLinearEquiv.symm_apply_apply]
end GlobalTheory.BcUnique
