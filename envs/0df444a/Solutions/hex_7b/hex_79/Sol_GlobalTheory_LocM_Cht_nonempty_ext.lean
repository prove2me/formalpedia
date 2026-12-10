-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.nonempty_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:14:06.132421+00:00
-- url     : https://prove2.me/submissions/e339b1ae-e457-4841-8325-efd76d45a2ac

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ff.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemMaximalIdealBall
import Theorems.hex_ce.hex_35.Thm_GlobalTheory_Published_SemiAbelianHomExtension_dvr
import Theorems.hex_ef.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_dvr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
variable {ct : At S κ p}
variable {y : DVP ct}
variable {Z : ct.Mdl} {e : Ext y}
namespace GlobalTheory.LocM.Cht
theorem _root_.solution (y : DVP ct) : Nonempty (Ext y) := by
  haveI := y.dvr
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible ↥(intO ↥y.K)
  exact ⟨⟨y.K, le_rfl, RingHom.Finite.of_surjective _ fun x => ⟨x, rfl⟩, π, hπ⟩⟩
end GlobalTheory.LocM.Cht
