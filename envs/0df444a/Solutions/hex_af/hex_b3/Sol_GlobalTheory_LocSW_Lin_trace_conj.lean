-- Prove2me | solution 1 for GlobalTheory.LocSW.Lin.trace_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:48:06.242766+00:00
-- url     : https://prove2.me/submissions/865940df-3146-4b99-ba60-5f42d59c405a

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Theorems.hex_60.hex_67.Thm_GlobalTheory_LocSW_Lin_algebraMap_trace
import Theorems.hex_93.hex_79.Thm_GlobalTheory_AdLat_UnitRoot_invol
import Theorems.hex_3e.hex_57.Thm_GlobalTheory_WeilM_IsQuad_algebraMap_injective
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_WeilM_IsQuad_invol
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.LocSW GlobalTheory.LocSW.Lin
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] {c : A →ₐ[k] A} {δ : A} {β ν κ : Type} [Fintype β]
  [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ] {JB : Matrix β β A} [Invertible (2 : k)]
namespace GlobalTheory.LocSW.Lin
theorem _root_.solution (h : IsQuad c δ) (z : A) : Algebra.trace k A (c z) = Algebra.trace k A z :=
  h.algebraMap_injective (by rw [algebraMap_trace h, algebraMap_trace h, h.invol, add_comm])
end GlobalTheory.LocSW.Lin
