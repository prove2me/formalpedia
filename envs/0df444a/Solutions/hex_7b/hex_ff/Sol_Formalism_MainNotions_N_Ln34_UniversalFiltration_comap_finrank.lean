-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.comap_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:15.199786+00:00
-- url     : https://prove2.me/submissions/ca84a101-e250-4c02-bcb9-4a6f5c16d289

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
    (Phi : (Fin r → LL) →ₗ[LL] X) (hinj : Function.Injective Phi) (S : Submodule LL X) :
    finrank LL ↥(S.comap Phi) = finrank LL ↥(LinearMap.range Phi ⊓ S) := by
  rw [← Submodule.map_comap_eq]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq
end Formalism.MainNotions.N.Ln34.UniversalFiltration
