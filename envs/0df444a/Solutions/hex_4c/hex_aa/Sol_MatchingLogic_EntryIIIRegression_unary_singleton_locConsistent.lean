-- Prove2me | solution 1 for MatchingLogic.EntryIIIRegression.unary_singleton_locConsistent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:43:49.566372+00:00
-- url     : https://prove2.me/submissions/e82c3d35-abec-45ab-83a8-2e50150266db

module
public import Definitions.hex_64.hex_31.Def_LeanPool_MatchingLogic_EntryIII_Completion
public import Definitions.hex_62.hex_e7.Def_LeanPool_MatchingLogic_EntryIII_Countertheory
public import Mathlib.Logic.Equiv.List
public import Definitions.hex_95.hex_f4.Def_LeanPool_MatchingLogic_EntryIII_CanonicalConstruction
public import Definitions.hex_b1.hex_ab.Def_LeanPool_MatchingLogic_EntryIII_Conclusion
public import Definitions.hex_6c.hex_d6.Def_LeanPool_MatchingLogic_EntryIII_SignatureRestriction
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.Nat
public import Definitions.hex_f4.hex_ca.Def_LeanPool_MatchingLogic_EntryIII_Regression
public import Theorems.hex_51.hex_41.Thm_MatchingLogic_EntryIIIRegression_locConsistent_of_semantic_point
public import Theorems.hex_3e.hex_d0.Thm_MatchingLogic_EntryIIIRegression_unary_has_semantic_point

set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic MatchingLogic.EntryIIIRegression
open Set
namespace MatchingLogic.EntryIIIRegression
theorem _root_.solution :
    LocConsistent ({unaryPattern} : Set (Pattern AuditSig Nat)) :=
  locConsistent_of_semantic_point auditModel auditRho false
    unary_has_semantic_point
end MatchingLogic.EntryIIIRegression
