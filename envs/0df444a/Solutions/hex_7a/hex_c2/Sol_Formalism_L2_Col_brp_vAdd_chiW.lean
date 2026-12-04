-- Prove2me | solution 1 for Formalism.L2.Col.brp_vAdd_chiW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:13.540629+00:00
-- url     : https://prove2.me/submissions/04f76997-fdac-4cd6-960d-70ab58513e2a

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
import Theorems.hex_84.hex_09.Thm_Formalism_L2_Col_brp_vAdd_pow
import Theorems.hex_f5.hex_7c.Thm_Formalism_L2_Col_brp_vAdd_zpow
import Theorems.hex_9c.hex_48.Thm_Formalism_L2_Col_chiW_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : DomWeight n) (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin n) K) :
    (n : ℤ) * vAdd w (chiW K lam B) = (wsum lam * (dimW K lam : ℤ)) * vAdd w (B : Matrix (Fin n) (Fin n) K).det := by
  have := congrArg (vAdd w) (chiW_pow K lam B)
  rwa [brp_vAdd_pow, brp_vAdd_zpow] at this
end Formalism.L2.Col
