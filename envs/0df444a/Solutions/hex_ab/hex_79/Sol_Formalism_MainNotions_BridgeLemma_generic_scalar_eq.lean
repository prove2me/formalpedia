-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.generic_scalar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:38:10.827369+00:00
-- url     : https://prove2.me/submissions/0505c92c-eefd-422c-97cc-3be6461ddf89

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hid : ∀ t : D.s.Term u u', D.s.isId t → D.s.Gterm t = 0) :
    genScal D u u' = f3 D * gaG D * (∑' p : scalG D u u', D.s.pval p.1).re := by
  classical
  unfold genScal f3
  congr 2
  rw [tsum_subtype (scalG D u u') (fun p => D.s.pval p)]
  refine tsum_congr (fun p => ?_)
  by_cases hp : p ∈ scalG D u u'
  · rw [Set.indicator_of_mem hp, if_pos ⟨hp.2, hp.1.1.2.1, hp.1.2.2.1⟩]
  · rw [Set.indicator_of_notMem hp, if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hp ⟨⟨⟨fun h => h2 (hid _ h), h2, h1.1⟩, ⟨fun h => h3 (hid _ h), h3, h1.2.1⟩⟩, h1⟩
end Formalism.MainNotions.BridgeLemma
