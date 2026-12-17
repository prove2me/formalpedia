-- Prove2me | solution 1 for GlobalTheory.InvFactor.tv_lieMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:55.953724+00:00
-- url     : https://prove2.me/submissions/a6c831fc-f08d-4bc5-bead-db041da52523

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_76.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisRaynaudTangentInvariantFields
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_b8.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCommGroupSchemeHomTangentAtOriginSurjectivStatement
import Definitions.hex_95.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldOfTangentVectorLinearCombinaStatement
import Definitions.hex_08.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldPullbackAlongGroupHomStatement
import Definitions.hex_85.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisPullbackMatrixInvariantFieldsRaynaud

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvFactor
variable {R : Type} [CommRing R] {G B : Over (Sp R)} [GrpObj G] [GrpObj B] [IsCommMonObj G] [IsCommMonObj B]
namespace GlobalTheory.InvFactor
theorem _root_.solution (q : G ⟶ B) [IsMonHom q] (v : TanM (𝟙 (Sp R)) G) : tv (lieMap q v) = tv v ≫ q := rfl
end GlobalTheory.InvFactor
