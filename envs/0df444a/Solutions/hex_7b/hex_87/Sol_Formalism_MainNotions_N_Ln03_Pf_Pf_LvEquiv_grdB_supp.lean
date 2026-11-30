-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.Pf_LvEquiv_grdB_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:31:48.347969+00:00
-- url     : https://prove2.me/submissions/3eb29e4b-0c13-4111-a849-fc4d512ffc2a

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_41.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvEquiv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {LL Ks : Type} [Field LL] [CommRing Ks] [Algebra LL Ks]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (τ : Ks ≃ₐ[LL] Ks) (a : LLˣ) (x : HahnSeries ℤ Ks) :
    (grdB τ a x).support ⊆ x.support := by
  intro i hi h0
  apply hi
  change algebraMap LL Ks ((a ^ i : LLˣ) : LL) * τ (x.coeff i) = 0
  rw [h0, map_zero, mul_zero]
end Formalism.MainNotions.N.Ln03.Pf
