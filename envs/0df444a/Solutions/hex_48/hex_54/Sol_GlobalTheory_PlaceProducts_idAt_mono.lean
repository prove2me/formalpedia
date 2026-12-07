-- Prove2me | solution 1 for GlobalTheory.PlaceProducts.idAt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:48:09.984714+00:00
-- url     : https://prove2.me/submissions/ad94ec91-d9b6-46c8-8c66-00bd738352a3

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_66.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceStabilizerPartialProductsFiniteSet
import Theorems.hex_2f.hex_fc.Thm_GlobalTheory_PlaceProducts_mem_idAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.PlaceProducts
open Classical Matrix
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}
namespace GlobalTheory.PlaceProducts
theorem _root_.solution {P : Pl D → Prop} {v : Pl D} (hv : P v) {x : AE D} (hx : x ∈ idAt D (· = v)) : x ∈ idAt D P := by
  obtain ⟨h1, h2⟩ := mem_idAt.1 hx
  exact mem_idAt.2 ⟨h1, fun w hw => h2 w fun h => hw (h ▸ hv)⟩
end GlobalTheory.PlaceProducts
