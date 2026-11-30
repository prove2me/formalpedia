-- Prove2me | solution 1 for GlobalTheory.UU.ExpExt.sec_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:39:32.725735+00:00
-- url     : https://prove2.me/submissions/ef07aa48-c8ba-4657-b02f-4efb9768dd7a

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
import Theorems.hex_78.hex_6a.Thm_GlobalTheory_UU_ExpExt_comb_inj
import Theorems.hex_c4.hex_f7.Thm_GlobalTheory_UU_ExpExt_comb_surj
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ExpExt
open GlobalTheory.QCoh.Qcqs TopologicalSpace
variable {V W : Type} [CommRing V] [CommRing W] [Algebra V W] {n : ℕ} (b : Module.Basis (Fin n) V W)
  {X Y : Scheme.{0}} {p : X ⟶ Spec (.of V)} {q : Y ⟶ Spec (.of W)} {π : Y ⟶ X}
variable (H : IsPullback π q p (Spec.map (CommRingCat.ofHom (algebraMap V W))))
include H
namespace GlobalTheory.UU.ExpExt
theorem _root_.solution {X₀ : Scheme.{0}} {L : LB X₀} {K : Type} [Fintype K] (φ : K → (X ⟶ X₀)) {ε : K → ℤ}
    {φ' : K → (Y ⟶ X₀)} (hφ : ∀ k, π ≫ φ k = φ' k) (σ : LB.Sec (LB.LinComb L φ' ε)) :
    ∃ τ : Fin n → LB.Sec (LB.LinComb L φ ε), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J →
      sval σ r z J = ∑ i, gs (r ≫ q) z ⊤ (cst (b i)) * sval (τ i) (r ≫ π) z J := by
  obtain rfl : (fun k => π ≫ φ k) = φ' := funext hφ
  have l : ∀ j, π ⁻¹ᵁ LB.wchart L φ j ≤ LB.wchart L (fun k => π ≫ φ k) j :=
    fun j y hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k
  choose a ha using fun j => comb_surj b H ((Y.presheaf.map (homOfLE (l j)).op).hom (σ.f j))
  have hv : ∀ j (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z), r z ∈ π ⁻¹ᵁ LB.wchart L φ j →
      gs r z (LB.wchart L (fun k => π ≫ φ k) j) (σ.f j) =
        ∑ i, gs (r ≫ q) z ⊤ (cst (b i)) * gs (r ≫ π) z _ (a j i) := fun j Z r z hz =>
    (gs_res r z (l j) hz _).symm.trans (ha j Z r z hz)
  have hc : ∀ j j', (fun i => (X.presheaf.map (homOfLE (inf_le_left :
        LB.wchart L φ j ⊓ LB.wchart L φ j' ≤ LB.wchart L φ j)).op).hom (a j i)) =
      fun i => @id Γ(X, LB.wchart L φ j ⊓ LB.wchart L φ j') ((LB.LinComb L φ ε).g j j').val * (X.presheaf.map (homOfLE (inf_le_right :
        LB.wchart L φ j ⊓ LB.wchart L φ j' ≤ LB.wchart L φ j')).op).hom (a j' i) := fun j j' =>
    comb_inj b H fun y hy => by
      have e : ∀ i, gs (𝟙 Y ≫ π) y (LB.wchart L φ j ⊓ LB.wchart L φ j') (@id Γ(X, LB.wchart L φ j ⊓ LB.wchart L φ j') ((LB.LinComb L φ ε).g j j').val *
          (X.presheaf.map (homOfLE (inf_le_right :
            LB.wchart L φ j ⊓ LB.wchart L φ j' ≤ LB.wchart L φ j')).op).hom (a j' i)) =
          (trF (fun k => π ≫ φ k) ε (𝟙 Y) y j j').val * gs (𝟙 Y ≫ π) y _ (a j' i) := fun i =>
        (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans
          (congrArg Units.val (gm_linComb L φ ε (𝟙 Y ≫ π) y j j' hy.1 hy.2))) (gs_res _ y _ hy _))
      refine (Finset.sum_congr rfl fun i _ => congrArg _ (gs_res (𝟙 Y ≫ π) y inf_le_left hy _)).trans
        (Eq.trans ?_ (Finset.sum_congr rfl fun i _ => congrArg _ (e i)).symm)
      rw [← hv j _ (𝟙 Y) y hy.1, sec_trans σ (𝟙 Y) y (l j hy.1) (l j' hy.2), hv j' _ (𝟙 Y) y hy.2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  refine ⟨fun i => ⟨fun j => a j i, fun j j' => congrFun (hc j j') i⟩, fun Z r z J hJ => ?_⟩
  refine (hv _ Z r z (Set.mem_iInter.2 fun k => hJ (r ≫ π ≫ φ k))).trans
    (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  exact (sval_of (L := L) (φ := φ) (ε := ε) ⟨fun j => a j i, fun j j' => congrFun (hc j j') i⟩ (r ≫ π) z J
    (fun k => J (r ≫ π ≫ φ k)) (fun k => by rw [Category.assoc])).symm
end GlobalTheory.UU.ExpExt
