-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.iotaOQ_norm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:01:33.423888+00:00
-- url     : https://prove2.me/submissions/fb092fb2-cf27-4f0e-9104-029cffbbe7f0

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (i : N.Loc) (z : ℤ_[N.l i]) :
    ‖iotaOQ N A i (algebraMap ℤ_[N.l i] (N.O i) z)‖ ≤ 1 := by
  have : iotaOQ N A i (algebraMap ℤ_[N.l i] (N.O i) z) =
      algebraMap ℚ_[N.l i] (Qbar (N.l i)) (z : ℚ_[N.l i]) := A.iotaQ_alg i z
  rw [this, norm_algebraMap']
  exact PadicInt.norm_le_one z
end Formalism.MainNotions.SumRepresentations
