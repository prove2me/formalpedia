-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.inj_of_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:18.226067+00:00
-- url     : https://prove2.me/submissions/ffbb6c93-98d0-4b9b-97eb-bbdde1b95c90

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
open scoped TensorProduct
namespace Formalism.MainNotions.N.Ln34.UniversalFiltration
theorem _root_.solution {LL X : Type*} [Field LL] [AddCommGroup X] [Module LL X] {r : ℕ}
    (Phi : (Fin r → LL) →ₗ[LL] X) (I : Submodule LL X) (hI : LinearMap.range Phi = I)
    (hdim : finrank LL ↥I = r) : Function.Injective Phi := by
  have h1 := LinearMap.finrank_range_add_finrank_ker Phi
  rw [hI, hdim, Module.finrank_fin_fun] at h1
  have h0 : finrank LL ↥(LinearMap.ker Phi) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.1 h0
end Formalism.MainNotions.N.Ln34.UniversalFiltration
