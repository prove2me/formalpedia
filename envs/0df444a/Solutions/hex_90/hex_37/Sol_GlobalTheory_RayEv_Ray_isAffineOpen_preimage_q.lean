-- Prove2me | solution 1 for GlobalTheory.RayEv.Ray.isAffineOpen_preimage_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:11:53.232818+00:00
-- url     : https://prove2.me/submissions/7c60430c-4718-405f-bafd-ecf6fd0f1269

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLinearHomPull
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_a3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharBundlePrimitive
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_c2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageProjectionAbelianPart
import Theorems.hex_8a.hex_36.Thm_GlobalTheory_RayEv_Ray_isAffineHom_q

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
noncomputable section
namespace GlobalTheory.RayEv.Ray
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (Q : DegPre R) (O : Type)
    [CommRing O] [StarRing O] [Module O Q.X] (oa : Q.OAct O) (Y : Ray oa) (V : Q.P.A.left.affineOpens),
    IsAffineOpen (Y.q.left ⁻¹ᵁ V.1) := by
  intro R _ _ Q O _ _ _ oa Y V
  haveI := Y.isAffineHom_q
  exact V.2.preimage Y.q.left
end GlobalTheory.RayEv.Ray
