-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.GenPf.isDVR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:47:08.932631+00:00
-- url     : https://prove2.me/submissions/9b2b6bc9-f356-4784-8608-53d3a5a0e4af

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Theorems.hex_ac.hex_a8.Thm_Formalism_MainNotions_N_Ln34_GenPf_valuationRing
import Theorems.hex_72.hex_07.Thm_Formalism_MainNotions_N_Ln34_GenPf_not_isField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.GenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln34.GenPf
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) : IsDiscreteValuationRing ↥(OL LL) := by
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI : ValuationRing ↥(OL LL) := valuationRing P LL
  haveI : IsNoetherianRing ↥(OL LL) := integralClosure.isNoetherianRing (A := ℤ_[l]) (K := ℚ_[l]) ↥LL.1
  exact ((IsDiscreteValuationRing.TFAE ↥(OL LL) (not_isField P LL)).out 1 0).mp (valuationRing P LL)
end Formalism.MainNotions.N.Ln34.GenPf
