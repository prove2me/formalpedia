-- Prove2me | solution 1 for GlobalTheory.LocM.Check.homSh_inv_of_gIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:15:20.852529+00:00
-- url     : https://prove2.me/submissions/44db6f21-ab83-4111-862f-2971f06d7c26

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.BoundaryLocalData GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Check
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
namespace GlobalTheory.LocM.Check
theorem _root_.solution (ct : At S κ p) (sh : ShfSt ct) {Z : ct.Mdl} {F₁ F₂ : ct.Sh Z} (φ : ct.GIso F₁ F₂) :
    ct.IsInv (sh.homSh F₁ F₂) := sh.homSh_inv _ _ φ.isInv_left φ.isInv_right
end GlobalTheory.LocM.Check
