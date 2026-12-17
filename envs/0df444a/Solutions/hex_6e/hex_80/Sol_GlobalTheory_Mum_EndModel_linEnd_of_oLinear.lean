-- Prove2me | solution 1 for GlobalTheory.Mum.EndModel.linEnd_of_oLinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:05:32.6055+00:00
-- url     : https://prove2.me/submissions/fbb2afc7-08f1-44fb-9f91-86cc93b92bb3

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_NeTopOfAdmissibleBase
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
import Definitions.hex_56.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSquareUnique
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_0f.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinEndOfOLinear
import Theorems.hex_52.hex_e0.Thm_GlobalTheory_Mum_EndModel_thickMap_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_65.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiagonalPowerBalanced_PowTauBalanced_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.EndModel
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))}
  {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.Mum.EndModel
theorem _root_.solution (U : UnifPre I D A G) (O : Type) [Ring O] [StarRing O] [Module O D.toPre.X]
    (ιD : D.OAct O) (ιA : A.OAct O) (ιG : RingAct G O) (hl : U.OLinear O ιD ιA ιG) (a : O) :
    LinEnd U (ιD.onB.act a) (DistribSMul.toAddMonoidHom D.toPre.X (star a)) (ιG.act a) := by
  have := ιG.hom a
  refine ⟨this, fun e => inferInstance, fun e => thickMap_map _ e, fun e => hl.q_lin e a, fun e => ?_⟩
  obtain ⟨t, ht, hi⟩ := hl.i_lin e a
  exact ⟨t, ht, hi⟩
end GlobalTheory.Mum.EndModel
