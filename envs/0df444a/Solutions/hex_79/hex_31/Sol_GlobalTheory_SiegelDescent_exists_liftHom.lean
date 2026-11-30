-- Prove2me | solution 1 for GlobalTheory.SiegelDescent.exists_liftHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:53.827124+00:00
-- url     : https://prove2.me/submissions/600e5956-2dd2-4ff0-91dd-47063a9d0ff0

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgClosedJoinOfTwoFieldExtensions
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeDescentSmoothDimensionStatement
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleTrivialIsoDescendFieldStatement
import Definitions.hex_14.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingFieldExtensionIffStatement
import Definitions.hex_62.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelObjectOfDescendedData
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.SiegelDescent
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} {f : S' ⟶ S} {φ : G'.left ⟶ G.left}
variable [GrpObj G] [GrpObj G']
namespace GlobalTheory.SiegelDescent
theorem _root_.solution (h : IsGrpPullback G' G f φ) (T : Over S') (T₀ : Over S) (τ : T.left ⟶ T₀.left)
    (hτ : τ ≫ T₀.hom = T.hom ≫ f) :
    ∃ ρ : (T₀ ⟶ G) →* (T ⟶ G'), ∀ x₀ x, ρ x₀ = x ↔ x.left ≫ φ = τ ≫ x₀.left := by
  let r : (T₀ ⟶ G) → (T ⟶ G') := fun x₀ => Over.homMk
    (h.1.lift (τ ≫ x₀.left) T.hom (by rw [Category.assoc, Over.w, hτ])) (h.1.lift_snd _ _ _)
  have hr : ∀ x₀, (r x₀).left ≫ φ = τ ≫ x₀.left := fun x₀ => h.1.lift_fst _ _ _
  have key : ∀ x₀ x, r x₀ = x ↔ x.left ≫ φ = τ ≫ x₀.left := fun x₀ x =>
    ⟨fun e => e ▸ hr x₀, fun e => Over.OverMorphism.ext
      (h.1.hom_ext ((hr x₀).trans e.symm) (by rw [Over.w, Over.w]))⟩
  let U : Over.mk (T.hom ≫ f) ⟶ T₀ := Over.homMk τ hτ
  refine ⟨MonoidHom.mk' r fun a b => (key _ _).2 ?_, key⟩
  rw [← h.2 T (r a) (r b) (U ≫ a) (U ≫ b) (hr a).symm (hr b).symm, ← MonObj.comp_mul]
  rfl
end GlobalTheory.SiegelDescent
