-- Prove2me | solution 1 for GlobalTheory.AmbCrd.frm_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:14:23.967347+00:00
-- url     : https://prove2.me/submissions/3bcac863-26af-4a97-8f73-6c810de79498

import Mathlib
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.AmbCrd
open Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.AmbCrd
theorem _root_.solution {n : ℕ} (H : Matrix (Fin n) (Fin n) K) (v : InfinitePlace K) (h : (H.map v.embedding).PosDef) :
    frm H v = frameOf (H.map v.embedding) := by
  unfold frm
  rw [if_pos h]
end GlobalTheory.AmbCrd
