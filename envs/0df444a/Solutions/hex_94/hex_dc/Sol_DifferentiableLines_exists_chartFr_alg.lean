-- Prove2me | solution 1 for DifferentiableLines.exists_chartFr_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:15.764486+00:00
-- url     : https://prove2.me/submissions/bd476835-6aa4-451e-bdad-755c290ebf28

import Definitions.hex_4e.hex_97.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_ExistsChartFrBor
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_e6.hex_3d.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_OpenImmersionCompStructureEqGeneric
import Theorems.hex_b2.hex_be.Thm_DifferentiableLines_openImmersion_comp_structure_eq_generic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_Models_Cpt_openImmersion_comp_structure_eq_generic
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt
noncomputable section
open DifferentiableLines
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open Limits GlobalTheory.CxPts Filter Topology
namespace DifferentiableLines
theorem _root_.solution (T : TorFlag Xo c) {S : Type} [CommRing S] [Algebra c.F S] (z : Sp S ⟶ T.X.YY)
    (hO : ⊤ ≤ z ⁻¹ᵁ flagOpen T.X) (hs : z ≫ flagStr T.X = spMap (algebraMap c.F S)) (k : T.X.F.J)
    (hz : ⊤ ≤ z ⁻¹ᵁ T.X.F.U k) : ∃ Q : FrPt Xo c S, T.X.F.ChartFr k z hz Q := by
  have hr : Set.range z ⊆ Set.range T.X.inc := by
    rintro _ ⟨s, rfl⟩; exact (opensRange_inc T.X).ge (hO (Set.mem_univ s))
  obtain ⟨w, rfl⟩ : ∃ w, w ≫ T.X.inc = z := ⟨_, IsOpenImmersion.lift_fac T.X.inc z hr⟩
  refine (T.X.exists_chartFr w ?_ k hz).imp fun _ => And.left
  rw [← hs, ← openImmersion_comp_structure_eq_generic T.Y, ← pullback.condition_assoc, Category.assoc]
end DifferentiableLines
