-- Prove2me | solution 1 for GlobalTheory.AbLaw.PerfOfModel.coord_termMap_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:46:40.566386+00:00
-- url     : https://prove2.me/submissions/17c315e7-ccbe-4f9b-a811-ce289ac77f88

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_9c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijOnKerAndExactOfQuasiIsoBaseChange
import Definitions.hex_97.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMatricesOfProjectiveComplex
import Definitions.hex_a4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactCechOneOfH1Zero
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Theorems.hex_6a.hex_3e.Thm_GlobalTheory_AbLaw_SecOn_coord_pullLE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.PerfOfModel
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {Y Y' : Scheme.{0}}
  {f : Y ⟶ Spec (CommRingCat.of R)} {f' : Y' ⟶ Spec (CommRingCat.of R')} {π : Y' ⟶ Y}
  (M : LB Y) {κ : Type} [LinearOrder κ] (D : κ → Y.Opens)
variable {M D}
namespace GlobalTheory.AbLaw.PerfOfModel
theorem _root_.solution (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    {a : ℕ} (v : Fin a → R') (x : Fin a → (cechLB f M D).X 0)
    (s : {s : Finset κ // s.card = 0 + 1}) (j : M.ι)
    (h : π ⁻¹ᵁ ((⨅ i ∈ s.1, D i) ⊓ M.U j) ≤ (⨅ i ∈ s.1, π ⁻¹ᵁ D i) ⊓ (M.pull π).U fun _ => j) :
    rs Y' h (SecOnR.coord (f := f') (termMap M D w 0 (∑ k, v k ⊗ₜ[R] x k) s) fun _ => j) =
      ∑ k, cst f' (π ⁻¹ᵁ ((⨅ i ∈ s.1, D i) ⊓ M.U j)) (v k) *
        (π.app _).hom (SecOnR.coord (f := f) (x k s) j) := by
  let F : (cechLB f' (M.pull π) fun i => π ⁻¹ᵁ D i).X 0 →+
      Γ(Y', π ⁻¹ᵁ ((⨅ i ∈ s.1, D i) ⊓ M.U j)) :=
    AddMonoidHom.mk' (fun y => rs Y' h (SecOnR.coord (f := f') (y s) fun _ => j))
      fun y z => map_add (rs Y' h) _ _
  change F (termMap M D w 0 _) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change rs Y' h (SecOnR.coord (f := f') (v k • SecOnR.pull M w _ _ (preimage_biInf D π s.1).ge (x k s)) fun _ => j) = _
  refine (congrArg (rs Y' h) (SecOnR.coord_base_smul _ _ _)).trans
    ((map_mul (rs Y' h) _ _).trans (congrArg₂ (· * ·) (rs_cst f' h _) ?_))
  refine (congrArg (rs Y' h) (SecOn.coord_pullLE π (preimage_biInf D π s.1).ge (x k s) _)).trans ?_
  rw [Scheme.Hom.app_eq_appLE]
  exact GlobalTheory.LB.resG_appLE π _ _ _
end GlobalTheory.AbLaw.PerfOfModel
