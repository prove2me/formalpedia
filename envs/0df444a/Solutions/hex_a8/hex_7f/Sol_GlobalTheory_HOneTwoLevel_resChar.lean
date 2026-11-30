-- Prove2me | solution 1 for GlobalTheory.HOneTwoLevel.resChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:33:17.15262+00:00
-- url     : https://prove2.me/submissions/c061504d-d10b-4c0b-8d64-ffed46f4bdda

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_c6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixedStatement
import Definitions.hex_0a.hex_47.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_PfCohScalarsVanish
import Definitions.hex_2b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H1H2LocalDuality
import Theorems.hex_68.hex_fd.Thm_GlobalTheory_HOneTwoLevel_l_mem_max

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HOneTwoLevel
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
namespace GlobalTheory.HOneTwoLevel
theorem _root_.solution (N : NData R H what₂) (i : N.Loc) : CharP (IsLocalRing.ResidueField (N.O i)) (N.l i) := by
  rw [CharP.charP_iff_prime_eq_zero (N.lPrime i).out, ← map_natCast (IsLocalRing.residue (N.O i)),
    IsLocalRing.residue_eq_zero_iff]
  exact l_mem_max N i
end GlobalTheory.HOneTwoLevel
