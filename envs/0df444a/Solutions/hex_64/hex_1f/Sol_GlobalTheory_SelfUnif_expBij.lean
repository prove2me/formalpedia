-- Prove2me | solution 1 for GlobalTheory.SelfUnif.expBij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:07:48.675292+00:00
-- url     : https://prove2.me/submissions/a0d23f6a-5981-4d70-854a-bf4098eb2c5b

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
import Theorems.hex_65.hex_35.Thm_P2M_GlobalTheory_SelfUnif_prod_fam__d00fe7a0a364
import Theorems.hex_0e.hex_fc.Thm_GlobalTheory_SelfUnif_famFE
import Theorems.hex_52.hex_6d.Thm_GlobalTheory_SelfUnif_exists_genericIso
import Theorems.hex_9f.hex_98.Thm_GlobalTheory_SelfUnif_expands_iff
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_e4.hex_df.Thm_GlobalTheory_IndivisibleSection_exists_pull_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val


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
theorem _root_.solution (hG : GlobalFnsSt) [IsNoetherianRing R] (hI : I ≤ Ideal.jacobson ⊥) (k : ℕ) :
    (selfPre D A eA hA hw).ExpBij k := by
  obtain ⟨κ, hκ⟩ := exists_genericIso D
  have hκ' : κ.inv ≫ pullback.fst D.toPre.P.A.hom (jK R) = (DegPre.prB D.toPre (FractionRing R)).left := by
    rw [← hκ, κ.inv_hom_id_assoc]
  have hL := D.toPre.P.isLB
  have key := expands_iff D A eA hA hw hI κ hκ k
  refine ⟨fun s => ?_, fun F => ?_⟩
  · choose t ht using fun α : D.toPre.X => IndivisibleSection.exists_pull_val (L := D.toPre.P.L) hL s κ.inv
      (φ' := DegPre.famφ D.toPre (FractionRing R) α) (ε' := DegPre.famε k)
      (fun U _ h => by rw [prod_famφ, Fintype.prod_unique, hκ'])
    refine ⟨⟨t, famFE D _ hG k t⟩, (key s _).2 fun Z r z J hJ => ?_, fun F hF => DVR.fam_ext fun α j => ?_⟩
    · refine Eq.trans ?_ (ht 0 Z _ z J hJ).symm
      rw [Category.assoc, κ.hom_inv_id, Category.comp_id]
    · obtain rfl : α = 0 := Subsingleton.elim _ _
      refine sec_ext_val hL (fun y J hJ => ?_) j
      have a := (key s F).1 hF _ κ.inv y J hJ
      rw [κ.inv_hom_id] at a
      refine a.symm.trans (Eq.trans ?_ (ht 0 _ _ y J hJ).symm)
      rw [Category.id_comp]
  · obtain ⟨s, hs⟩ := IndivisibleSection.exists_pull_val hL (F.s 0) κ.hom
      (φ' := fun _ : Fin 1 => pullback.fst D.toPre.P.A.hom (jK R)) (ε' := fun _ => (k : ℤ))
      (fun U _ h => by rw [prod_famφ D _ k 0 (fun ψ => h (κ.hom ≫ ψ)), Fintype.prod_unique, hκ])
    refine ⟨s, (key s F).2 hs, fun s' hs' => DVR.SecOps.sec_ext (sec_ext_val hL fun y J hJ => ?_)⟩
    exact ((key s' F).1 hs' _ _ y J hJ).trans (hs _ _ y J hJ).symm
end GlobalTheory.SelfUnif
