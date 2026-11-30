-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.comap_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:19.072242+00:00
-- url     : https://prove2.me/submissions/b77e745e-2223-4e47-a72f-85a06611b9c5

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds
import Theorems.hex_7b.hex_ff.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_comap_finrank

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
    (Phi : (Fin r → LL) →ₗ[LL] X) (hinj : Function.Injective Phi) (I : Submodule LL X)
    (hre : LinearMap.range Phi = I) (S : Submodule LL X) {k : ℕ} (h : finrank LL ↥(I ⊓ S) = k) :
    finrank LL ↥(S.comap Phi) = k := by
  rw [comap_finrank Phi hinj, hre]
  exact h
end Formalism.MainNotions.N.Ln34.UniversalFiltration
