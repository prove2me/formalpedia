-- Prove2me | solution 1 for GlobalTheory.T.coneAt_interior_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:56:13.995099+00:00
-- url     : https://prove2.me/submissions/c986455d-4889-4d3d-a752-bef99f19c148

import Mathlib
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtInteriorPoint
import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_f3.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtInteriorPointStatement
import Theorems.hex_ac.hex_83.Thm_GlobalTheory_GenFan_coneAt_j
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} (φ : InvFun (𝓞 E)) (Y : Model Xo c (RingHom.id c.F)) (w : Xo.XF c), GlobalTheory.GenFan.ConeAt (ConeO H φ) Y (Y.j w) := by
  first | exact @GlobalTheory.GenFan.coneAt_j | exact GlobalTheory.GenFan.coneAt_j | (intros; apply GlobalTheory.GenFan.coneAt_j <;> assumption)
end _root_.GlobalTheory.T
