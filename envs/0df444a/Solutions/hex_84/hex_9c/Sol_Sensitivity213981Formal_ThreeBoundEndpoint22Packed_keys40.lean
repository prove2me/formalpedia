-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys40
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T00:40:30.412988+00:00
-- url     : https://prove2.me/submissions/197f251d-bb33-4cec-8703-ba1c49b709ec

import Definitions.hex_62.hex_e3.Def_Sensitivity213981Formal_Endpoint22PackedTree040
import Definitions.hex_79.hex_81.Def_Sensitivity213981Formal_Endpoint22RecordTreeData040
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_50.hex_ba.Def_Sensitivity213981Formal_RelaxedPackedTreeMatch
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith


namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
namespace ThreeBoundEndpoint22Packed
open ThreeBoundRelaxedPacked
theorem keys40_0 : subtree40_0.checkKeys=true := by decide +kernel
theorem keys40_1 : subtree40_1.checkKeys=true := by decide +kernel
theorem keys40_2 : subtree40_2.checkKeys=true := by decide +kernel
theorem keys40_3 : subtree40_3.checkKeys=true := by decide +kernel
theorem keys40_4 : subtree40_4.checkKeys=true := by decide +kernel
theorem keys40_5 : subtree40_5.checkKeys=true := by decide +kernel
theorem keys40_6 : subtree40_6.checkKeys=true := by decide +kernel
theorem keys40_7 : subtree40_7.checkKeys=true := by decide +kernel
theorem keys40 : subtree40.checkKeys=true := by
  simp only [subtree40,Tree.checkKeys,keys40_0,keys40_1,keys40_2,keys40_3,keys40_4,keys40_5,keys40_6,keys40_7,Bool.and_self]


end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.checkKeys
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree40)
  Bool.true := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys40
