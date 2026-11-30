-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.DeltaValuation.unit_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:36.583617+00:00
-- url     : https://prove2.me/submissions/c89f7230-8cc3-46cf-bf24-3493141be737

import Definitions.hex_5f.hex_5c.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_WachTwistTheoremDeltaClause
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Theorems.hex_1d.hex_38.Thm_Formalism_RepresentationBoundsCohomology_BR_DeltaValuation_nonunit_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG IsDiscreteValuationRing
open Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
theorem _root_.solution {l m : ℕ} (hl : ¬ IsUnit (l : O)) (h : Nat.Coprime m l) : IsUnit (m : O) := by
  have h1 : IsCoprime (m : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.mpr h
  obtain ⟨a, b, hab⟩ := h1
  have h2 : (a : O) * (m : O) + (b : O) * (l : O) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → O) hab
  by_contra hm
  have h3 : (a : O) * (m : O) + (b : O) * (l : O) ∈ nonunits O :=
    IsLocalRing.nonunits_add (by rw [mul_comm]; exact nonunit_mul hm _)
      (by rw [mul_comm]; exact nonunit_mul hl _)
  rw [h2] at h3
  exact h3 isUnit_one
end Formalism.RepresentationBoundsCohomology.BR.DeltaValuation
