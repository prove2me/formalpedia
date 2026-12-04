-- Prove2me | solution 1 for GlobalTheory.FramedCMPointCompare.frame_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:43:16.27749+00:00
-- url     : https://prove2.me/submissions/44335582-d7f7-4f8d-8180-3a63712cf465

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
open GlobalTheory.SecTransport GlobalTheory.SecTieEx
open GlobalTheory GlobalTheory.FramedCMPointCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} {c : Coeff l}
variable {D : D7}
namespace GlobalTheory.FramedCMPointCompare
theorem _root_.solution {r : ℕ} (Xx : DataX E r) {X : Data E r} (hX : Xx.toData = X) (x : Frame X.Ψ r) :
    (hX ▸ x : Frame Xx.Ψ r) = IndefiniteRowSideFullHecke.LatticeLetterSources.frameOf Xx hX x := by
  subst hX; rfl
end GlobalTheory.FramedCMPointCompare
