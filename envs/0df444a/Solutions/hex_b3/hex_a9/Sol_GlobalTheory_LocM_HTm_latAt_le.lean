-- Prove2me | solution 1 for GlobalTheory.LocM.HTm.latAt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:55:03.634967+00:00
-- url     : https://prove2.me/submissions/77bd2353-6621-4ec1-b571-2080de56b739

import Mathlib
import Definitions.hex_cf.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsQuasicoherentDualOm
import Definitions.hex_1c.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtOmPHtEval
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_HTSheaf_fibLat_le
import Theorems.hex_3b.hex_d8.Thm_GlobalTheory_LocM_At_isGrpPullback_htToMdl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField
open scoped TensorProduct NNReal CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.Twist (resM)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTSheaf GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.HTm
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} (ct : At S κ p) {Z : ct.Mdl} {n : ℕ}
variable (h : HTOn Z n) (y : ct.Pt Z)
namespace GlobalTheory.LocM.HTm
theorem _root_.solution (M : Sub Z.om) : latAt ct y M ≤ (htpTrue ct).om y :=
  letI : Fact p.Prime := ⟨ct.hp⟩
  letI := A.H.starRing
  fibLat_le (ct.isGrpPullback_htToMdl y) M
end GlobalTheory.LocM.HTm
