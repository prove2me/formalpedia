-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.map_smul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:49:31.162636+00:00
-- url     : https://prove2.me/submissions/5d327dbd-4491-436b-8b85-cb4c4f35c5cd

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_44.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LowestWeightCNonpos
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] {ι : Type} {n : ℕ} [NeZero n]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (c : O) (hc : c ≠ 0) (x : MvPolynomial (ι × Fin n) O) :
    MvPolynomial.map (algebraMap O (KK O)) x =
      (algebraMap O (KK O) c)⁻¹ • MvPolynomial.map (algebraMap O (KK O)) (c • x) := by
  have ha : algebraMap O (KK O) c ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O (KK O))).mpr hc
  rw [MvPolynomial.smul_eq_C_mul x c, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul,
    smul_smul, inv_mul_cancel₀ ha, one_smul]
end Formalism.MainNotions.Proposition5Numerics
