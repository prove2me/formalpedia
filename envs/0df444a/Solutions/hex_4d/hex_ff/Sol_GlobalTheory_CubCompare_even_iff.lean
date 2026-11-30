-- Prove2me | solution 1 for GlobalTheory.CubCompare.even_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:11:45.330652+00:00
-- url     : https://prove2.me/submissions/98e1085e-f497-4556-b954-3449c4d97724

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubCompare
variable {S S' : Scheme.{0}}
variable {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
variable {L : RigLB G} {i : H ⟶ G}
variable {c : CubicalStr G L} [IsMonHom i]
namespace GlobalTheory.CubCompare
theorem _root_.solution {P : CP G} (a : CubTriv P.c i) {σ} (R : RigMul P.L i a.s σ) : a.Even ↔ IsEven (toCubSym P) i σ := by
  refine forall_congr' fun T => ⟨fun h z J hJ t => ?_, fun h t z J hJ => ?_⟩
  · refine (R T z J hJ _).trans (Eq.trans ?_ (congrArg _ (R T z J hJ _).symm))
    rw [h t z J hJ, _root_.mul_assoc]; rfl
  · have e := ((R T z J hJ _).symm.trans (h z J hJ t)).trans (congrArg _ (R T z J hJ _))
    exact mul_right_cancel (e.trans (_root_.mul_assoc _ _ _).symm)
end GlobalTheory.CubCompare
