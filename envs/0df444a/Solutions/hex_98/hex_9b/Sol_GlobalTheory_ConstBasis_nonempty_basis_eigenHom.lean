-- Prove2me | solution 1 for GlobalTheory.ConstBasis.nonempty_basis_eigenHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:01:31.285578+00:00
-- url     : https://prove2.me/submissions/95be659e-1605-40fd-a639-5a53849e1247

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroupStatement
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackPullbackMap
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstBasis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.ConstBasis
theorem _root_.solution {O k X : Type} [CommRing O] [IsDomain O] [Field k] [AddCommGroup X] [Module O X]
    [Module.Finite O X] (τ : O →+* k) (hτ : Function.Injective τ) :
    Nonempty (Module.Basis (Fin (Module.finrank O X)) k (Diag.eigenHom X τ)) := by
  let : Algebra O k := τ.toAlgebra
  have : FaithfulSMul O k := (faithfulSMul_iff_algebraMap_injective _ _).mpr hτ
  let e : (X →ₗ[O] k) ≃ₗ[k] Diag.eigenHom X τ :=
    { toFun := fun f => ⟨f.toAddMonoidHom, fun a x => f.map_smul a x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨f.1.toAddHom, fun a x => f.2 a x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' := LinearMap.liftBaseChangeEquiv (R := O) (M := X) (N := k) k
  have := Module.Finite.equiv (e'.symm ≪≫ₗ e)
  refine ⟨Module.finBasisOfFinrankEq _ _ ?_⟩
  rw [← (e'.symm ≪≫ₗ e).finrank_eq, ← (TensorProduct.isBaseChange O X k).finrank_eq]
  exact Subspace.dual_finrank_eq
end GlobalTheory.ConstBasis
