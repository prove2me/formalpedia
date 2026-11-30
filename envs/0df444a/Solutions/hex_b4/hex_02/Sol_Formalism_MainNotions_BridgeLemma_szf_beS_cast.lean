-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_beS_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:33.003901+00:00
-- url     : https://prove2.me/submissions/81f30d03-1b5d-4d46-bd9c-bc65faeb71a4

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (R : Ranks) (P : HCParam R) {k : ℕ} (κ T T' : ℝ) (u u' : Fin k → ℝ) (Y : ℝ) :
    beS κ R.rS (lamSH R P) T T' u u' Y = beS κ R.rS (lamS R P) T T' u u' Y := by
  have hc : ∀ Z : ℂ, Formalism.QuantumDeterminants.capP (fun s => (lamSH R P s : ℂ)) Z = Formalism.QuantumDeterminants.capP (fun s => (lamS R P s : ℂ)) Z := by
    intro Z
    unfold Formalism.QuantumDeterminants.capP lamSH
    exact Fintype.prod_equiv (finCongr (dimS_eq R)) _ _ (fun s => rfl)
  unfold beS
  rw [hc, hc]
end Formalism.MainNotions.BridgeLemma
