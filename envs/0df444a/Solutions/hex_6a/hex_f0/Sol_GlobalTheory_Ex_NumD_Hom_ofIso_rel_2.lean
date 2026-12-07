-- Prove2me | solution 2 for GlobalTheory.Ex.NumD.Hom.ofIso_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:42:05.556708+00:00
-- url     : https://prove2.me/submissions/d7c0f7ea-f7c2-4a7c-beb1-239cdbe46c09

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.NumD GlobalTheory.Ex.NumD.Hom
variable {O O' : Type} [CommRing O] [CommRing O'] {f : O →+* O'} {N : NumD O} {N' : NumD O'} (I : NumD.Hom f N N')
local notation "F" => Units.map (RingHom.toMonoidHom f)
theorem solution {M M' : NumD O} (J : NumD.Iso M M') (g : M.Gt) (g' : M'.Gt) :
    (ofIso J).Rel g g' ↔ J.Rel g g' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
