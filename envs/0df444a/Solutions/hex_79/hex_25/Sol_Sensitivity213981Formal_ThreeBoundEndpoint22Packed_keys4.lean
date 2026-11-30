-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys4
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-27T00:35:30.542969+00:00
-- url     : https://prove2.me/submissions/85b1b118-4957-4203-b228-7b139cb9cf37

import Definitions.hex_ee.hex_1f.Def_Sensitivity213981Formal_Endpoint22PackedTree004
import Definitions.hex_a3.hex_54.Def_Sensitivity213981Formal_Endpoint22RecordTreeData004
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
theorem keys4_0 : subtree4_0.checkKeys=true := by decide +kernel
theorem keys4_1 : subtree4_1.checkKeys=true := by decide +kernel
theorem keys4_2 : subtree4_2.checkKeys=true := by decide +kernel
theorem keys4_3 : subtree4_3.checkKeys=true := by decide +kernel
theorem keys4_4 : subtree4_4.checkKeys=true := by decide +kernel
theorem keys4_5 : subtree4_5.checkKeys=true := by decide +kernel
theorem keys4_6 : subtree4_6.checkKeys=true := by decide +kernel
theorem keys4_7 : subtree4_7.checkKeys=true := by decide +kernel
theorem keys4 : subtree4.checkKeys=true := by
  simp only [subtree4,Tree.checkKeys,keys4_0,keys4_1,keys4_2,keys4_3,keys4_4,keys4_5,keys4_6,keys4_7,Bool.and_self]


end ThreeBoundEndpoint22Packed

end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundRelaxedPacked.Tree.checkKeys
    Sensitivity213981Formal.ThreeBoundEndpoint22Packed.subtree4)
  Bool.true := @Sensitivity213981Formal.ThreeBoundEndpoint22Packed.keys4
