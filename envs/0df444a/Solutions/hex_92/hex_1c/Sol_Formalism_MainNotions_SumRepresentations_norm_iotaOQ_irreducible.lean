-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.norm_iotaOQ_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:30:38.694002+00:00
-- url     : https://prove2.me/submissions/43d37db9-1584-4683-a91c-553631318066

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_e4.hex_98.Thm_Formalism_MainNotions_SumRepresentations_norm_iotaOQ_unit
import Theorems.hex_20.hex_db.Thm_Formalism_MainNotions_SumRepresentations_norm_iotaOQ_l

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution {ϖ : N.O i} (hϖ : Irreducible ϖ) : ‖iotaOQ N A i ϖ‖ < 1 := by
  have hl := norm_iotaOQ_l N A i
  have hl0 : ((N.l i : ℕ) : N.O i) ≠ 0 := by
    intro h
    have h1 : iotaOQ N A i ((N.l i : ℕ) : N.O i) = ((N.l i : ℕ) : Qbar (N.l i)) := map_natCast _ _
    rw [h, map_zero] at h1
    exact (Nat.cast_ne_zero.2 (N.lPrime i).out.ne_zero) h1.symm
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hϖ
  rw [hu, map_mul, map_pow, norm_mul, norm_pow, norm_iotaOQ_unit, one_mul] at hl
  by_contra hcon
  push Not at hcon
  exact absurd (one_le_pow₀ hcon) (not_le.2 hl)
end Formalism.MainNotions.SumRepresentations
