-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys6
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T00:35:38.110408+00:00
-- url     : https://prove2.me/submissions/7ba6e363-b84a-43ac-887e-02570d400992

import Definitions.hex_45.hex_85.Def_Sensitivity213981Formal_Endpoint22PackedTree006
import Definitions.hex_e6.hex_eb.Def_Sensitivity213981Formal_Endpoint22RecordTreeData006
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
theorem keys6_0 : subtree6_0.checkKeys=true := by decide +kernel
theorem keys6_1 : subtree6_1.checkKeys=true := by decide +kernel
theorem keys6_2 : subtree6_2.checkKeys=true := by decide +kernel
theorem keys6_3 : subtree6_3.checkKeys=true := by decide +kernel
theorem keys6_4 : subtree6_4.checkKeys=true := by decide +kernel
theorem keys6_5 : subtree6_5.checkKeys=true := by decide +kernel
theorem keys6_6 : subtree6_6.checkKeys=true := by decide +kernel
theorem keys6_7 : subtree6_7.checkKeys=true := by decide +kernel
theorem keys6 : subtree6.checkKeys=true := by
  simp only [subtree6,Tree.checkKeys,keys6_0,keys6_1,keys6_2,keys6_3,keys6_4,keys6_5,keys6_6,keys6_7,Bool.and_self]


end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.checkKeys
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree6)
  Bool.true := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys6
