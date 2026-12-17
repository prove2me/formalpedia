-- Prove2me | solution 1 for GlobalTheory.Mum.AdjEnd.keepsIota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:06.342043+00:00
-- url     : https://prove2.me/submissions/f110bc76-130c-4382-9720-c1716a07221d

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FunctorialOfUnif
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_5f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfIsClosedImmersionOfThickeningsOfIsProper
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MemOfNonempty
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_0f.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinEndOfOLinear
import Definitions.hex_d2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointUniqueDegenerationDataStatement
import Definitions.hex_87.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationEndomorphismCarriesPeriodPointBalaStatement
import Definitions.hex_28.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointUniformisationEndomorphismLiesOverAdjoint
import Theorems.hex_ea.hex_f6.Thm_GlobalTheory_T_uniformisationEndomorphism_carries_periodPoint_balanced


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.AdjEnd
namespace GlobalTheory.Mum.AdjEnd
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ U : Unif (maximalIdeal R) D A G, ∀ (a a' : D.toPre.P.A ⟶ D.toPre.P.A) (h h' : D.toPre.X →+ D.toPre.X), EndData D.toPre a a' h h' → ∀ E : EndU U.toUnifPre, E.aB = a → E.h = h' → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (y : D.toPre.X) (g g' : GtPtF D.toPre F), GtPtF.IsIota y g → E.Act g g' → GtPtF.IsIota (h y) g' := GlobalTheory.T.uniformisationEndomorphism_carries_periodPoint_balanced
end GlobalTheory.Mum.AdjEnd
