-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.CoefGe.aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:48:37.790655+00:00
-- url     : https://prove2.me/submissions/5bf5b34e-1940-427b-b287-6eea67bf6190

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_44.hex_b7.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_sum
import Theorems.hex_0f.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_mul
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial
import Theorems.hex_49.hex_78.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_pow
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum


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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ τ : Type}
namespace Formalism.MainNotions.Proposition5Numerics
namespace CoefGe
theorem _root_.solution (f : σ → MvPolynomial τ (KK O)) (hf : ∀ v, CoefGe p (f v) 0) {F : MvPolynomial σ (KK O)} {t : ℝ}
    (hF : CoefGe p F t) : CoefGe p (MvPolynomial.aeval f F) t := by
  rw [aeval_def, eval₂_eq]
  refine CoefGe.sum _ _ fun d _ => ?_
  have h1 : CoefGe p (algebraMap (KK O) (MvPolynomial τ (KK O)) (F.coeff d)) t := by
    rw [algebraMap_eq, C_apply]
    exact CoefGe.monomial _ (hF d)
  have h2 := CoefGe.mul h1 (CoefGe.prod d.support (fun i => f i ^ d i) fun i _ => CoefGe.pow (hf i) _)
  rwa [add_zero] at h2
end CoefGe
end Formalism.MainNotions.Proposition5Numerics
