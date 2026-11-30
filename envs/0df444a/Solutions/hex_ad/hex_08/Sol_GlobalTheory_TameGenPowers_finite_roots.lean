-- Prove2me | solution 1 for GlobalTheory.TameGenPowers.finite_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:04:16.994616+00:00
-- url     : https://prove2.me/submissions/65ff8f5b-a424-482d-a185-bafabb5e5cd1

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.TameGenPowers
open scoped Pointwise
namespace GlobalTheory.TameGenPowers
theorem _root_.solution (K : Type) [Field K] (m : ℕ) (hm : m ≠ 0) :
    {u : Kˣ | u ^ m = 1}.Finite := by
  haveI : NeZero m := ⟨hm⟩
  have : Finite (rootsOfUnity m K) := inferInstance
  have h := Set.toFinite ((rootsOfUnity m K : Subgroup Kˣ) : Set Kˣ)
  exact h.subset fun u hu => (mem_rootsOfUnity m u).2 hu
end GlobalTheory.TameGenPowers
