-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.psiR_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:32:47.970339+00:00
-- url     : https://prove2.me/submissions/39ab0821-5750-426b-9608-09f6cb06dc44

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e4.hex_b9.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_Psi_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (LL : ChainLetters N) (x : Tx r LL) :
    MvPolynomial.map (algebraMap O (KK O)) (psiR O LL x) = psiR (KK O) LL x :=
  Formalism.MainNotions.G.Joints.StandardMonomialSpace.Psi_map _ _ _
end Formalism.MainNotions.ColumnSystems.Pf
