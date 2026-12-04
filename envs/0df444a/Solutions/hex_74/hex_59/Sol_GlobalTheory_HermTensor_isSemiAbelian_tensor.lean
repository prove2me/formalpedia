-- Prove2me | solution 1 for GlobalTheory.HermTensor.isSemiAbelian_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:28:36.803057+00:00
-- url     : https://prove2.me/submissions/ff8b2d78-cee1-473c-a1a6-57d7aae74f6c

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_17.hex_a0.Thm_GlobalTheory_PowGrp_isSemiAbelian_pow
import Theorems.hex_dd.hex_dd.Thm_GlobalTheory_SS_isSemiAbelian_of_retract
import Theorems.hex_ea.hex_f5.Thm_GlobalTheory_Serre_IsTensor_of_isSemiAbelian
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensorLB GlobalTheory.HomComb
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HermTensor
variable {S : Scheme.{0}} {G A T T' : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
variable {O : Type} [CommRing O] [StarRing O] {M : Type} [AddCommGroup M] [Module O M]
  {a : OAct O G} {b : OAct O A} (t : IsTensor A b G a M) (P : Summand O M) (h : HermForm O M)
namespace GlobalTheory.HermTensor
theorem _root_.solution {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]
    [Module.Projective O M] {a : OAct O G} {b : OAct O A} (t : IsTensor A b G a M) (hG : IsSemiAbelian G) :
    IsSemiAbelian A := by
  obtain ⟨n, ρ, -, hr⟩ := t.exists_retract
  exact GlobalTheory.SS.isSemiAbelian_of_retract S _ A (GlobalTheory.PowGrp.isSemiAbelian_pow S _ G n (Out.powIsPowGrp G n) hG)
    ⟨inferInstance, t.of_isSemiAbelian hG⟩ ρ.i ρ.r hr ρ.retract
end GlobalTheory.HermTensor
