-- Prove2me | solution 1 for MatchingLogic.EntryIIIRegression.bot_not_empty_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:42:57.307064+00:00
-- url     : https://prove2.me/submissions/a5af47e6-2a5a-4a5c-92fa-c89ab98a272e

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
public import Theorems.hex_5b.hex_a5.Thm_MatchingLogic_EntryIIIRegression_bot_not_global_consequence
public import Theorems.hex_13.hex_9f.Thm_MatchingLogic_soundness


set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic MatchingLogic.EntryIIIRegression
open Set
namespace MatchingLogic.EntryIIIRegression
theorem _root_.solution :
    ¬ Provable (∅ : Set (Pattern AuditSig Nat)) .bot := by
  intro hp
  exact bot_not_global_consequence (soundness _ _ hp)
end MatchingLogic.EntryIIIRegression
