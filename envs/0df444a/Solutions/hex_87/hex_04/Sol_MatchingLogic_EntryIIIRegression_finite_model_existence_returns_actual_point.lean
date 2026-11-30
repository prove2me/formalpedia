-- Prove2me | solution 1 for MatchingLogic.EntryIIIRegression.finite_model_existence_returns_actual_point
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:46:31.292797+00:00
-- url     : https://prove2.me/submissions/44a2576a-a952-4a20-abda-19530c9f3efa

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
public import Theorems.hex_e3.hex_d1.Thm_MatchingLogic_EntryIIIRegression_top_list_locConsistent
public import Theorems.hex_49.hex_b6.Thm_MatchingLogic_finiteLocalModelExistence


set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic MatchingLogic.EntryIIIRegression
open Set
namespace MatchingLogic.EntryIIIRegression
theorem _root_.solution :
    ∃ (M : Model AuditSig) (rho : Nat → M.carrier) (u : M.carrier),
      u ∈ M.denoteSet rho
        {delta : Pattern AuditSig Nat |
          delta ∈ [(Pattern.tp : Pattern AuditSig Nat)]} :=
  finiteLocalModelExistence [(Pattern.tp : Pattern AuditSig Nat)]
    top_list_locConsistent
end MatchingLogic.EntryIIIRegression
