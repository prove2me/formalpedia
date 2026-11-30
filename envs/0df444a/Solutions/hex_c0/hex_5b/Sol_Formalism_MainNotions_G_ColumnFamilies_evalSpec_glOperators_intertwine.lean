-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.evalSpec_glOperators_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:40:24.487829+00:00
-- url     : https://prove2.me/submissions/aa24e657-cf8d-4665-8050-2615a06fac73

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial
import Theorems.hex_9d.hex_ca.Thm_Formalism_MainNotions_LemmaBAlt_Tev_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {F : Type} [Field F] [CharZero F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (dcd : Fin k → Option (Fin m)) (hd1 : ∀ a, dcd (e a) = some a)
    (hd2 : ∀ c a, dcd c = some a → c = e a) (y : Fin N × Fin k → F) (a b : Fin m)
    (x : MvPolynomial (Fin N × Fin k) F) :
    (Tev dcd y).toLinearMap (glOpsE F LL S e a b x) = glOps F m LL S a b ((Tev dcd y).toLinearMap x) :=
  Tev_inter LL e dcd hd1 hd2 S y a b x
end Formalism.MainNotions.G.ColumnFamilies
