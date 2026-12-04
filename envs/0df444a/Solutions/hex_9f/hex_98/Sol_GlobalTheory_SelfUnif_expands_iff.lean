-- Prove2me | solution 1 for GlobalTheory.SelfUnif.expands_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:00:35.473857+00:00
-- url     : https://prove2.me/submissions/dd2d3258-47f9-4c16-bb0f-de3dcb8843a4

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_SelfUnif_exists_spread_pow
import Theorems.hex_0e.hex_45.Thm_P2M_GlobalTheory_SelfUnif_prod_fam_B_5920a111c770
import Theorems.hex_36.hex_da.Thm_GlobalTheory_SelfUnif_expandsAll_iff
import Theorems.hex_50.hex_12.Thm_GlobalTheory_BoxFamScalar_secScal_of_pointwise
import Theorems.hex_75.hex_d9.Thm_GlobalTheory_BoxFamScalar_sval_of_secScal
import Theorems.hex_7c.hex_b5.Thm_GlobalTheory_SecSpread_isUnit_cst
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SelfUnif
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (D : DegData R I) [Subsingleton D.toPre.X]
  (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (eA : (Over.pullback (jK R)).obj D.toPre.P.A ≅ A.A)
  (hA : IsMonHom eA.hom)
  (hw : ∃ w : LB.Iso (A.L.pull eA.hom.left) (D.toPre.P.L.pull (pullback.fst D.toPre.P.A.hom (jK R))), w.IsGen)
namespace GlobalTheory.SelfUnif
theorem _root_.solution [IsNoetherianRing R] (hI : I ≤ Ideal.jacobson ⊥)
    (κ : pullback D.toPre.P.A.hom (jK R) ≅ (DegPre.BF D.toPre (FractionRing R)).left)
    (hκ : κ.hom ≫ (DegPre.prB D.toPre (FractionRing R)).left = pullback.fst D.toPre.P.A.hom (jK R)) (k : ℕ)
    (s : LB.Sec (LB.LinComb D.toPre.P.L (fun _ : Fin 1 => pullback.fst D.toPre.P.A.hom (jK R)) (fun _ => (k : ℤ))))
    (F : Fam D.toPre (FractionRing R) k) :
    (selfPre D A eA hA hw).Expands k s F ↔ ∀ (Z : Scheme.{0}) (r : Z ⟶ pullback D.toPre.P.A.hom (jK R)) (z : Z) J,
      Good D.toPre.P.L z J → sval s r z J = sval (F.s 0) (r ≫ κ.hom) z J := by
  have hL := D.toPre.P.isLB
  have hb : κ.hom ≫ (DegPre.BF D.toPre (FractionRing R)).hom = pullback.snd D.toPre.P.A.hom (jK R) ≫ jK R := by
    rw [← Over.w (DegPre.prB D.toPre (FractionRing R)), ← Category.assoc, hκ, pullback.condition]
  have gc : ∀ {Y Z : Scheme.{0}} (p : Y ⟶ Sp R) (r : Z ⟶ Y) (z : Z) (a : R), gs r z ⊤ (scal p a) = cst (r ≫ p) z a :=
    fun p r z a => gs_pull r p z ⊤ trivial _
  constructor
  · rintro ⟨d, hd, σ, f, h₁, h₂, h₃⟩ Z r z J hJ
    have a := BoxFamScalar.sval_of_secScal (L := D.toPre.P.L) h₁ r z hJ
    have b := BoxFamScalar.sval_of_secScal (h₂ 0) (r ≫ κ.hom) z hJ
    have c := (expandsAll_iff D A eA hA hw hI k σ f).1 h₃ _ (r ≫ pullback.fst D.toPre.P.A.hom (jK R)) z J hJ
    rw [Category.assoc, hκ, gc, Category.assoc, hb] at b
    rw [gc] at a
    have hu : IsUnit (cst (r ≫ pullback.snd D.toPre.P.A.hom (jK R) ≫ jK R) z d) := by
      have := SecSpread.isUnit_cst (K := FractionRing R) (φ := r ≫ pullback.fst D.toPre.P.A.hom (jK R))
        (p := D.toPre.P.A.hom) (π := r ≫ pullback.snd D.toPre.P.A.hom (jK R))
        (by rw [Category.assoc, Category.assoc, pullback.condition]) z hd
      rwa [Category.assoc, pullback.condition] at this
    exact hu.mul_left_cancel (a.symm.trans (c.trans b))
  · intro h
    have := D.toPre.P.isAb.smooth
    have := D.toPre.P.isAb.proper
    obtain ⟨d, hd, θ, hθ⟩ := exists_spread_pow (K := FractionRing R)
      (IsPullback.of_hasPullback D.toPre.P.A.hom (jK R)) hL k s
    choose f hf using fun α : D.toPre.X => exists_sec hL (φ' := D.toPre.famφB α) (ε' := DegPre.famε k)
      (fun U _ h => by rw [prod_famφB, Fintype.prod_unique]) θ
    have h₁ : GeneratorPullback.SecScal D.toPre.P.L _ _ s _ _ θ (pullback.fst D.toPre.P.A.hom (jK R))
        (scal (pullback.snd D.toPre.P.A.hom (jK R) ≫ jK R) d) := BoxFamScalar.secScal_of_pointwise hL fun y J hJ => by
      rw [gc, Category.id_comp, Category.id_comp, ← pullback.condition]
      exact hθ y J hJ
    refine ⟨d, hd, θ, f, h₁, fun α => BoxFamScalar.secScal_of_pointwise hL fun y J hJ => ?_,
      (expandsAll_iff D A eA hA hw hI k θ f).2 fun Z r z J hJ => (hf 0 Z r z J hJ).symm⟩
    obtain rfl : α = 0 := Subsingleton.elim _ _
    have a := BoxFamScalar.sval_of_secScal h₁ κ.inv y hJ
    rw [h _ κ.inv y J hJ, gc, ← hκ, ← hb, κ.inv_hom_id_assoc, κ.inv_hom_id_assoc, κ.inv_hom_id] at a
    rw [hf 0 _ _ y J hJ, gc, Category.id_comp, Category.id_comp]
    exact a
end GlobalTheory.SelfUnif
