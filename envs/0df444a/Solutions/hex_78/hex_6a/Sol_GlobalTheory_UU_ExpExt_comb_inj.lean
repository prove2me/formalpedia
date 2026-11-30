-- Prove2me | solution 1 for GlobalTheory.UU.ExpExt.comb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:01.468527+00:00
-- url     : https://prove2.me/submissions/ed34d1b4-cdb7-481a-9880-e99382cb33ee

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsAffineHomOfIsPullbackSpecMap
import Definitions.hex_e6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullSecSval
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalSecComb
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFOfExpT
import Definitions.hex_5b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpansionSectionLineBundlePowerStatement
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
import Theorems.hex_65.hex_7f.Thm_GlobalTheory_UU_ExpExt_gs_comb
import Theorems.hex_6b.hex_14.Thm_GlobalTheory_UU_ExpExt_comb_bijective
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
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
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ExpExt
open GlobalTheory.QCoh.Qcqs TopologicalSpace
variable {V W : Type} [CommRing V] [CommRing W] [Algebra V W] {n : ℕ} (b : Module.Basis (Fin n) V W)
  {X Y : Scheme.{0}} {p : X ⟶ Spec (.of V)} {q : Y ⟶ Spec (.of W)} {π : Y ⟶ X}
variable (H : IsPullback π q p (Spec.map (CommRingCat.ofHom (algebraMap V W))))
include H
namespace GlobalTheory.UU.ExpExt
theorem _root_.solution {U : X.Opens} {a a' : Fin n → Γ(X, U)}
    (h : ∀ y ∈ π ⁻¹ᵁ U, ∑ i, gs (𝟙 Y ≫ q) y ⊤ (cst (b i)) * gs (𝟙 Y ≫ π) y U (a i) =
      ∑ i, gs (𝟙 Y ≫ q) y ⊤ (cst (b i)) * gs (𝟙 Y ≫ π) y U (a' i)) : a = a' := by
  funext i
  refine fn_ext fun x hx => ?_
  obtain ⟨_, ⟨O, hO, rfl⟩, hxO, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  have hle' : O ≤ U := hle
  have e : (fun i => (X.presheaf.map (homOfLE hle').op).hom (a i)) =
      fun i => (X.presheaf.map (homOfLE hle').op).hom (a' i) := (comb_bijective b H hO).1 (fn_ext fun y hy => by
    rw [gs_comb b O _ (𝟙 Y) y hy, gs_comb b O _ (𝟙 Y) y hy]
    simp only [gs_res (𝟙 Y ≫ π) y hle' hy]
    exact h y (hle' hy))
  exact (gs_res (𝟙 X) x hle' hxO _).symm.trans ((congrArg _ (congrFun e i)).trans (gs_res (𝟙 X) x hle' hxO _))
end GlobalTheory.UU.ExpExt
