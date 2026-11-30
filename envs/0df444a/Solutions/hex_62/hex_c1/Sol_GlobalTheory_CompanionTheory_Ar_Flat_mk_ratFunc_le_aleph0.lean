-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.mk_ratFunc_le_aleph0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:20:14.750252+00:00
-- url     : https://prove2.me/submissions/7a6f730d-72fb-4864-9d56-00f0f7649cae

import Mathlib
import Definitions.hex_9b.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ExtensionEmbeddings_ExtEmb
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Cardinal Polynomial IntermediateField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (F : Type) [Field F] (hF : Cardinal.mk F ≤ Cardinal.aleph0) :
    Cardinal.mk (RatFunc F) ≤ Cardinal.aleph0 := by
  have : Countable F[X] :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (max_le hF le_rfl))
  have hs : Function.Surjective (fun p : F[X] × F[X] =>
      algebraMap F[X] (RatFunc F) p.1 / algebraMap F[X] (RatFunc F) p.2) := by
    intro x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := F[X]) x
    exact ⟨(a, b), rfl⟩
  have : Countable (RatFunc F) := hs.countable
  exact Cardinal.mk_le_aleph0
end GlobalTheory.CompanionTheory.Ar.Flat
