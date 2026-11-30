-- Prove2me | solution 1 for DirectedMap.DihomotopicRel.equivalence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:26:16.710143+00:00
-- url     : https://prove2.me/submissions/7a4af7f9-7d95-43ea-83d6-93cd2ff97031

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_1c.hex_bc.Def_Lean4_stretch_path
import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy

set_option autoImplicit true
noncomputable section
open DirectedMap
open DirectedMap DirectedUnitInterval
open unitIAux
open scoped unitInterval
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
variable [DirectedSpace X] [DirectedSpace Y] [DirectedSpace Z]
open DirectedMap.DihomotopicRel
variable {S : Set X}
namespace DirectedMap.DihomotopicRel
theorem _root_.solution : Equivalence (fun f g : D(X, Y) => DihomotopicRel S f g) := by apply Relation.EqvGen.is_equivalence
end DirectedMap.DihomotopicRel
