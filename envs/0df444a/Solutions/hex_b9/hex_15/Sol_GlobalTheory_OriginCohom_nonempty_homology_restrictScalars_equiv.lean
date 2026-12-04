-- Prove2me | solution 1 for GlobalTheory.OriginCohom.nonempty_homology_restrictScalars_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:49:29.798811+00:00
-- url     : https://prove2.me/submissions/aa191764-ea4d-4649-8237-03ea1929eff1

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AcyclicityLemmaDepthDifferentialCokernelsFiniteL
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_7d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechFiniteVanishesOffOrigin
import Definitions.hex_4e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBallQuotientEqSumMulFdeg
import Definitions.hex_ab.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CokerDualMapEquivResidueFieldOfOrigin
import Definitions.hex_f2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularLocalRingAndRingKrullDimEqOfPolAV
import Definitions.hex_2f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankMumfordBundleCechHomologyOrigin
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KuennethOne.rs_self



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.OriginCohom
namespace GlobalTheory.OriginCohom
theorem _root_.solution {K R : Type} [CommRing K] [CommRing R]
    (a : K →+* R) {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of R))
    (f₀ : Y ⟶ Spec (CommRingCat.of K)) (w : f₀ = f ≫ Spec.map (CommRingCat.ofHom a)) (M : LB Y)
    {κ : Type} [LinearOrder κ] (D : κ → Y.Opens) (n : ℕ) :
    Nonempty ((cechLB f₀ M D).homology n ≃ₗ[K]
      (ModuleCat.restrictScalars a).obj ((cechLB f M D).homology n)) := by
  have hc (V : Y.Opens) (r : K) : cst f₀ V r = cst f V (a r) := by
    rw [← appLE_cst (π := 𝟙 Y) ((Category.id_comp f₀).trans w) (le_rfl : V ≤ 𝟙 Y ⁻¹ᵁ V) r]
    exact (rs_self le_rfl _).symm
  let e : secCube f₀ M D ≅ secCube f M D ⋙ ModuleCat.restrictScalars a :=
    Cube.isoMk (fun s =>
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r x =>
          congrArg (fun u : Γ(Y, ⨅ i ∈ s, D i) => u • (id x : SecOn M (⨅ i ∈ s, D i)))
            (hc (⨅ i ∈ s, D i) r) }) fun _ _ => rfl
  exact ⟨(HomologicalComplex.homologyMapIso
    ((cechFunctor κ K).mapIso e ≪≫ (cechRestrictScalarsIso a (secCube f M D)).symm) n ≪≫
    ((cechLB f M D).sc n).mapHomologyIso (ModuleCat.restrictScalars a)).toLinearEquiv⟩
end GlobalTheory.OriginCohom
