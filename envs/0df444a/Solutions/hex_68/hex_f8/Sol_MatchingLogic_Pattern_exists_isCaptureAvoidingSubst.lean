-- Prove2me | solution 1 for MatchingLogic.Pattern.exists_isCaptureAvoidingSubst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:36:35.509804+00:00
-- url     : https://prove2.me/submissions/d9353cf2-0ed3-4bb2-b9e7-0bb89dfa7de4

module
public import Definitions.hex_ef.hex_a4.Def_LeanPool_MatchingLogic_EntryIII_Fresh
public import Definitions.hex_17.hex_93.Def_LeanPool_MatchingLogic_ProofSystem
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Definitions.hex_69.hex_72.Def_LeanPool_MatchingLogic_EntryIII_Alpha
public import Definitions.hex_d7.hex_0d.Def_LeanPool_MatchingLogic_EntryIII_LocalTheory
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Definitions.hex_f2.hex_f7.Def_LeanPool_MatchingLogic_EntryIII_CaptureAvoiding
public import Theorems.hex_3b.hex_42.Thm_MatchingLogic_Pattern_captureAvoidingSubst_spec

set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature}
open MatchingLogic.Pattern
open scoped BigOperators
namespace MatchingLogic.Pattern
theorem _root_.solution (x y : Nat) (p : Pattern S Nat) :
    ∃ q, IsCaptureAvoidingSubst x y p q :=
  ⟨captureAvoidingSubst x y p, captureAvoidingSubst_spec x y p⟩
end MatchingLogic.Pattern
