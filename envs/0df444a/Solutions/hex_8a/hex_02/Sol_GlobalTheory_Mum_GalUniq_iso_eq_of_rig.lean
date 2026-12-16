-- Prove2me | solution 1 for GlobalTheory.Mum.GalUniq.iso_eq_of_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:15.084478+00:00
-- url     : https://prove2.me/submissions/af522bda-5910-4ed5-9436-ca8b2e4adedb

import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_2b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickenedUniformisedGroupPointExtStatement
import Definitions.hex_f4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinateValueEqOfMapsStatement
import Definitions.hex_9c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapUnique
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_e2.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_unique_of_rig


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
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.GalUniq
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
namespace GlobalTheory.Mum.GalUniq
theorem _root_.solution {s : R' →+* R'} {D' : DegPre R'} (F : D'.P.A.left ⟶ D'.P.A.left)
    (he : eSec D'.P.A ≫ F = specOf s ≫ eSec D'.P.A)
    (w w' : LB.Iso D'.P.L (D'.P.L.pull F)) (hw : w.IsGen) (hw' : w'.IsGen)
    (hr : LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec D'.P.A) (fun _ => 1)) D'.rig
      (rigPullOf F (specOf s) he D'.P.L D'.rig))
    (hr' : LB.Gen.Maps (LB.linCombIso w' (K := PUnit) (fun _ => eSec D'.P.A) (fun _ => 1)) D'.rig
      (rigPullOf F (specOf s) he D'.P.L D'.rig)) : w = w' :=
  iso_unique_of_rig GlobalTheory.globalFns_holds D'.P.A D'.P.isAb D'.P.isLB D'.P.isLB hw hw' hr hr'
end GlobalTheory.Mum.GalUniq
