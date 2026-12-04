-- Prove2me | solution 1 for GlobalTheory.T.symplectic_restriction_isotropic_part_eq_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:20:28.745268+00:00
-- url     : https://prove2.me/submissions/cdcf38a0-9af9-46bd-8642-4631e21e38fc

import Mathlib
import Definitions.hex_0d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticRestrictionIsotropicPartEqPairing
import Mathlib
import Definitions.hex_49.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfSymplZeroRight
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticRestrictionIsotropicPartEqPairingStatement
import Theorems.hex_78.hex_43.Thm_GlobalTheory_HalfAverage_sympl_restEmb_isoPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.HalfAverage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), IsIsoSplit V V' C B → ∀ K : Matrix (Fin r) (Fin V.rank) D.host.E, K * C = 1 → ∀ a t : Mx D W.rank r, symplO V W (restEmb V W K t) (isoPart V W C a) = halfSympl W a t := by
  first | exact @GlobalTheory.HalfAverage.sympl_restEmb_isoPart | exact GlobalTheory.HalfAverage.sympl_restEmb_isoPart | (intros; apply GlobalTheory.HalfAverage.sympl_restEmb_isoPart <;> assumption)
end _root_.GlobalTheory.T
