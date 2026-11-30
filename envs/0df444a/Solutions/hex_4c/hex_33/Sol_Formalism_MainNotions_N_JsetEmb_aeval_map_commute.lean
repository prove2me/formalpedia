-- Prove2me | solution 1 for Formalism.MainNotions.N.JsetEmb.aeval_map_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:12:29.641073+00:00
-- url     : https://prove2.me/submissions/bf819e66-3ff9-4419-b3b1-032d1a6052d5

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.WeaklyAdmissibleFiltrations Module Polynomial TensorProduct
variable {Qp K LL M : Type*} [Field Qp] [Field K] [Field LL] [Algebra Qp K] [Algebra Qp LL]
  [AddCommGroup M] [Module LL M]
namespace Formalism.MainNotions.N.JsetEmb
theorem _root_.solution (m : K →+* Module.End LL M)
    (hm : ∀ q, m (algebraMap Qp K q) = algebraMap LL _ (algebraMap Qp LL q)) (α : K) (g : Qp[X]) :
    aeval (m α) (g.map (algebraMap Qp LL)) = m (aeval α g) := by
  rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]
  exact congrArg (fun f => eval₂ f (m α) g) (RingHom.ext fun q => (hm q).symm)
end Formalism.MainNotions.N.JsetEmb
