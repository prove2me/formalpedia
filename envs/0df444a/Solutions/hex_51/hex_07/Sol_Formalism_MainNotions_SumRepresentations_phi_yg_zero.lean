-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.phi_yg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:11.103405+00:00
-- url     : https://prove2.me/submissions/9123cfa0-bac3-4cf6-99b0-ad37095a01db

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_b2.hex_64.Thm_Formalism_MainNotions_SumRepresentations_inY_yg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))}
  {π : N.X i} {S : IdempotentChoiceData N i}
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (c : Fin R.t) (φ : (S.X' → MatN N i) →ₗ[N.O i] KmodO (N.O i))
    (hφ : ∀ a, InR' N r S a → ∀ y, InY N r S y → φ (a * y) = S.ψχ c a • φ y) (γ : GE N)
    (a : S.X' → MatN N i) (ha : InR' N r S a) (hz : a * yg N r S γ = 0) (hu : IsUnit (S.ψχ c a)) :
    φ (yg N r S γ) = 0 := by
  have h := hφ a ha _ (inY_yg N r γ)
  rw [hz, map_zero] at h
  exact (hu.smul_eq_zero).1 h.symm
end Formalism.MainNotions.SumRepresentations
