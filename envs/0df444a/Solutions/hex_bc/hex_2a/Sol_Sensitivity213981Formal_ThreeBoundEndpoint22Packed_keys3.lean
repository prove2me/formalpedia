-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys3
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T00:36:24.666996+00:00
-- url     : https://prove2.me/submissions/d5c3ad5c-8be9-4a39-a2cd-b534724e8ba4

import Definitions.hex_ab.hex_28.Def_Sensitivity213981Formal_Endpoint22PackedTree003
import Definitions.hex_b7.hex_1d.Def_Sensitivity213981Formal_Endpoint22RecordTreeData003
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
theorem keys3_0 : subtree3_0.checkKeys=true := by decide +kernel
theorem keys3_1 : subtree3_1.checkKeys=true := by decide +kernel
theorem keys3_2 : subtree3_2.checkKeys=true := by decide +kernel
theorem keys3_3 : subtree3_3.checkKeys=true := by decide +kernel
theorem keys3_4 : subtree3_4.checkKeys=true := by decide +kernel
theorem keys3_5 : subtree3_5.checkKeys=true := by decide +kernel
theorem keys3_6 : subtree3_6.checkKeys=true := by decide +kernel
theorem keys3_7 : subtree3_7.checkKeys=true := by decide +kernel
theorem keys3 : subtree3.checkKeys=true := by
  simp only [subtree3,Tree.checkKeys,keys3_0,keys3_1,keys3_2,keys3_3,keys3_4,keys3_5,keys3_6,keys3_7,Bool.and_self]


end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.checkKeys
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree3)
  Bool.true := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys3
