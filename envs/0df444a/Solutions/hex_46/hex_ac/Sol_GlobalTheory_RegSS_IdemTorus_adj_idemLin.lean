-- Prove2me | solution 1 for GlobalTheory.RegSS.IdemTorus.adj_idemLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:07:25.981783+00:00
-- url     : https://prove2.me/submissions/4577deb8-dbbc-4b40-b649-8b1573648801

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamily
import Theorems.hex_e7.hex_20.Thm_GlobalTheory_RegSS_IdemTorus_adj_sum
import Theorems.hex_35.hex_a8.Thm_GlobalTheory_RegSS_adj_add
import Theorems.hex_a7.hex_1d.Thm_GlobalTheory_RegSS_adj_one
import Theorems.hex_4f.hex_83.Thm_GlobalTheory_RegSS_adj_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemTorus
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
  [DecidableEq ι]
namespace GlobalTheory.RegSS.IdemTorus
theorem _root_.solution (σ : A →+* A) {J : Matrix n n A} (hJ : IsUnit J.det) (p : ι → Matrix n n A)
    (c : ι → A) : adj σ J (idemLin p c) = idemLin (fun k => adj σ J (p k)) (fun k => σ (c k)) := by
  unfold idemLin
  rw [adj_add, adj_one σ hJ, adj_sum]
  simp_rw [adj_smul, map_sub, map_one]
end GlobalTheory.RegSS.IdemTorus
