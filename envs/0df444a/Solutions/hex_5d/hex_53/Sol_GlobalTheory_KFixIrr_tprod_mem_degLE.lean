-- Prove2me | solution 1 for GlobalTheory.KFixIrr.tprod_mem_degLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:24:57.442325+00:00
-- url     : https://prove2.me/submissions/99fec077-7d37-42b7-93c1-643916bdb716

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.KFixIrr
variable (ι : Type) [Fintype ι] (P Q R S : ℕ)
variable {ι P Q R S}
namespace GlobalTheory.KFixIrr
theorem _root_.solution (f : ι → Formalism.BasicNotions.TH.Pol P Q R S) {k : ℕ} (h : ∑ w, (f w).totalDegree ≤ k) :
    PiTensorProduct.tprod ℂ f ∈ degLE ι P Q R S k :=
  Submodule.subset_span ⟨f, h, rfl⟩
end GlobalTheory.KFixIrr
