-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.TheoremZeroData.rk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:43:41.909843+00:00
-- url     : https://prove2.me/submissions/a777e89b-330b-4e5a-83e5-b28ba54f3d50

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_2a.hex_02.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_span_iota_basis
import Theorems.hex_5a.hex_4a.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_TheoremZeroData_range_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P' : Type} [Group P'] [Finite P'] {c : OnConst}
  {O : OnObj S P' c} {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} [Algebra B.KO K]
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
namespace TheoremZeroData
theorem _root_.solution (t : TheoremZeroData O B P) (k : Bool) (j : Bs.J) :
    (t.run k j).X.rk (t.run k j).ka (B.Mlat (t.run k j).jn (t.run k j).ka) = O.nZ j := by
  have h1 : (t.run k j).X.rk (t.run k j).ka (B.Mlat (t.run k j).jn (t.run k j).ka) =
      finrank B.KO (B.Cusp (t.run k j).jn (t.run k j).ka) := by
    unfold WeightAlgebra.PJ.rk
    have := (t.isLattice_lattice k j).span_eq_top
    unfold Run.M0 at this
    rw [this, finrank_top]
  rw [h1]
  set b := Module.finBasis B.KO (B.Cusp (t.run k j).jn (t.run k j).ka)
  have hli := t.indep k j _ b b.linearIndependent
  have hsp := span_iota_basis (t.ι k j) (t.range_top k j) b
  have := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
  rw [Module.finrank_fin_fun, Fintype.card_fin] at this
  exact this.symm
end TheoremZeroData
end Formalism.MainNotions.Gaps.LocalGlobalPassage
