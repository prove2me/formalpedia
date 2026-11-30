-- Prove2me | solution 1 for GlobalTheory.SpanRing.inRing_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:17:33.114996+00:00
-- url     : https://prove2.me/submissions/1c07f3af-8f9a-41ab-b1f3-eb4f969e5f30

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Theorems.hex_bc.hex_89.Thm_GlobalTheory_SpanRing_mem_ringR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpanRing
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
variable {Γ X A : Type} [Group Γ] [CommRing A] {n : ℕ}
  (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
variable {T rep}
variable {Γ X A : Type} [Group Γ] [CommRing A] {n : ℕ}
  (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
variable {T rep}
namespace GlobalTheory.SpanRing
namespace _root_.GlobalTheory.SpanRing
theorem _root_.solution : _root_.GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.InRing T rep 1 :=
  (_root_.GlobalTheory.SpanRing.mem_ringR T rep _).1 (_root_.GlobalTheory.SpanRing.ringR T rep).one_mem
end _root_.GlobalTheory.SpanRing
end GlobalTheory.SpanRing
