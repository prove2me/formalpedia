-- Prove2me | solution 1 for GlobalTheory.EquivDesc.av_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:21:48.061065+00:00
-- url     : https://prove2.me/submissions/cf0b3285-a1d0-4461-ac4d-36cdc9e919de

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsStalkHom
import Theorems.hex_a0.hex_44.Thm_GlobalTheory_EquivDesc_val_eq_av
import Theorems.hex_a2.hex_b5.Thm_GlobalTheory_EquivDesc_av_change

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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU TopologicalSpace
noncomputable section
open GlobalTheory GlobalTheory.EquivDesc
variable {S : Scheme.{0}}
variable {G H : Over S} [GrpObj G] [GrpObj H] {i : H ⟶ G} {L : LB G.left}
variable {a : LB.Gen (LB.LinComb L (actφ i) ![1, -1])}
namespace GlobalTheory.EquivDesc
theorem _root_.solution [IsMonHom i] (hL : L.IsLB) (ha : a.IsGen) (hc : IsAct a) {T : Over S} (t t' : T ⟶ H) (x : T ⟶ G)
    (z : T.left) {k₁ k₂ k₃ : L.ι} (h₁ : (((t * t') ≫ i) * x).left z ∈ L.U k₁) (h₂ : ((t' ≫ i) * x).left z ∈ L.U k₂)
    (h₃ : x.left z ∈ L.U k₃) :
    av a (t * t') x z k₁ k₃ = av a t ((t' ≫ i) * x) z k₁ k₂ * av a t' x z k₂ k₃ := by
  obtain ⟨J, hJ⟩ := exists_good_pt hL z
  have e : (t ≫ i) * ((t' ≫ i) * x) = ((t * t') ≫ i) * x := by rw [MonObj.mul_comp, _root_.mul_assoc]
  have c := hc T t t' x z J hJ
  rw [val_eq_av, val_eq_av, val_eq_av] at c
  rw [av_change ha _ _ z h₁ h₃ (hJ _) (hJ _), av_change ha t _ z (by rw [e]; exact h₁) h₂ (hJ _) (hJ _),
    av_change ha t' _ z h₂ h₃ (hJ _) (hJ _), c, e]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
end GlobalTheory.EquivDesc
