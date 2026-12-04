-- Prove2me | solution 1 for GlobalTheory.exists_pelUnif_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:52:39.823947+00:00
-- url     : https://prove2.me/submissions/42d82983-2dbd-43ae-b507-17f45dbb24aa

import Mathlib
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NonemptyTorusExtensionOfIsPowGrp
import Definitions.hex_fb.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowAct
import Definitions.hex_9d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoCubePow
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoLinComb
import Definitions.hex_f5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RosatiAdjPow
import Definitions.hex_ce.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowDegDiagonalAction
import Definitions.hex_c5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PsiWeightZeroProduct
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PowPullbackHomExt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_cd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsSymmetricOfSymmetryGenerator
import Theorems.hex_34.hex_fc.Thm_GlobalTheory_isSymmetric_of_symmetry_generator
import Theorems.hex_fb.hex_a7.Thm_GlobalTheory_PowAdj_lbIso_cube_pow
import Theorems.hex_17.hex_a0.Thm_GlobalTheory_PowGrp_isSemiAbelian_pow
import Theorems.hex_b7.hex_7c.Thm_GlobalTheory_PowKernel_main
import Theorems.hex_97.hex_53.Thm_GlobalTheory_PowMap_main
import Theorems.hex_6f.hex_72.Thm_GlobalTheory_PowPrimitive_lbIso_cube_pow
import Theorems.hex_28.hex_7d.Thm_GlobalTheory_PsiWZeroProd_main
import Theorems.hex_6d.hex_91.Thm_GlobalTheory_exists_powAct
import Theorems.hex_8f.hex_2f.Thm_GlobalTheory_oLinear_of_unifPow
import Theorems.hex_f6.hex_03.Thm_GlobalTheory_powDeg_diagonal_action
import Theorems.hex_c7.hex_73.Thm_GlobalTheory_rosatiAdj_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of R))) (P : Geo.Tor.PELUnif I t) (j : ℕ), UnifPowSt3 (I := I) → (∃ D' : DegData R I, Nonempty (IsPowDeg D'.toPre P.D.toPre j)) → (∃ A' : PolAV (Spec (CommRingCat.of (FractionRing R))), Nonempty (IsPowPolAV A' P.A j)) → ∃ (t' : Geo.Tor.SAB H (Spec (CommRingCat.of R))) (P' : Geo.Tor.PELUnif I t') (pG : IsPowGrp t'.G t.G j) (pD : IsPowDeg P'.D.toPre P.D.toPre j) (pA : IsPowPolAV P'.A P.A j), Nonempty (UnifPowOf3 pD pA pG P'.U P.U) ∧ (∀ a i, t'.act.act a ≫ pG.pr i = pG.pr i ≫ t.act.act a) ∧ ∀ (a : NumberField.RingOfIntegers E) (x : P'.D.toPre.X), pD.xe (a • x) = a • pD.xe x := by
  intro hG R _ _ I E _ _ _ H t P j hU ⟨D', ⟨pD⟩⟩ ⟨A', ⟨pA⟩⟩
  letI := H.starRing
  let pG : IsPowGrp (powObj t.G j) t.G j := powIsPowGrp t.G j
  obtain ⟨U', ⟨Q⟩⟩ := hU P.D P.A t.G P.U j D' A' (powObj t.G j) pD pA pG
  obtain ⟨act', hact⟩ := (GlobalTheory.exists_powAct _ _ _ j pG).2 _ t.act
  have iso : Geo.Tor.LBIso U'.LG.L (boxLB t.PP.L pG.pr) := by
    rw [← P.bundle]; exact ⟨Q.wL, Q.wL_gen⟩
  let t' : Geo.Tor.SAB H (Spec (CommRingCat.of R)) :=
    { G := powObj t.G j
      semi := GlobalTheory.PowGrp.isSemiAbelian_pow _ _ _ j pG t.semi
      act := act'
      PP := U'.LG
      cub := U'.cubG
      sym := isSymmetric_of_symmetry_generator U'.LG U'.symG U'.symG_gen U'.symG_rig
      adj := fun a => GlobalTheory.PowAdj.lbIso_cube_pow _ _ _ j pG _ _ t.PP.isLB U'.LG.isLB iso _ _ _ _ (hact a) (hact (H.bar a)) (t.adj a)
      prim := GlobalTheory.PowPrimitive.lbIso_cube_pow _ _ _ j pG _ _ t.PP.isLB U'.LG.isLB iso _ _ (hact H.w0) t.prim }
  letI md : Module (NumberField.RingOfIntegers E) D'.toPre.X := pD.xe.module _
  have hx : ∀ (a : NumberField.RingOfIntegers E) (x : D'.toPre.X), pD.xe (a • x) = a • pD.xe x := fun a x =>
    pD.xe.apply_symm_apply _
  obtain ⟨oD', hoD⟩ := GlobalTheory.powDeg_diagonal_action hG R j _ _ pD _ hx P.oD
  obtain ⟨rA, hrA⟩ := (GlobalTheory.exists_powAct _ _ _ j pA.toIsPowGrp).1 _ P.oA.toRingAct
  let oA' : A'.OAct (NumberField.RingOfIntegers E) :=
    { toRingAct := rA
      rosati := fun a => GlobalTheory.rosatiAdj_pow _ _ _ j pA.toIsPowGrp _ _ P.A.isLB A'.isLB ⟨pA.w, pA.w_gen⟩ _ _ _ _ (hrA a)
        (hrA (star a)) (P.oA.rosati a) }
  let P' : Geo.Tor.PELUnif I t' :=
    { D := D'
      oD := oD'
      A := A'
      oA := oA'
      U := U'
      bundle := rfl
      lin := GlobalTheory.oLinear_of_unifPow R I j _ _ _ _ _ _ pD pA pG U' P.U Q _ hx P.oD oD' P.oA oA' t.act.toRingAct act'.toRingAct
        hoD hrA hact P.lin
      w0 := GlobalTheory.PsiWZeroProd.main R j _ _ pD _ hx P.oD oD' hoD H.w0 P.w0 }
  exact ⟨t', P', pG, pD, pA, ⟨Q⟩, hact, hx⟩
end GlobalTheory
