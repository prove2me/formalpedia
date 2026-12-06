-- Prove2me | solution 1 for GlobalTheory.ThetaTransport.exists_sec_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:33:44.542971+00:00
-- url     : https://prove2.me/submissions/400a69f7-c956-4401-a3f9-3f9a7fd77157

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
variable {X Y Y' : Scheme.{0}} {M : LB X} {K : Type} [Fintype K]
theorem solution (hM : M.IsLB) (φ : K → (Y ⟶ X)) (ε : K → ℤ) (m : Y' ⟶ Y) {I : Type}
    (t : I → (Y' ⟶ Y')) (ht : ∀ i, t i ≫ m = m)
    (hd : ∀ (U : Y.Opens) (f : Γ(Y', m ⁻¹ᵁ U)),
      (∀ i (e : m ⁻¹ᵁ U ≤ t i ⁻¹ᵁ (m ⁻¹ᵁ U)), ((t i).appLE _ _ e).hom f = f) →
      ∃! g : Γ(Y, U), (m.app U).hom g = f)
    (s : LB.Sec (LB.LinComb M (fun k => m ≫ φ k) ε))
    (hinv : ∀ i y J, Good M y J → sval s (t i) y J = sval s (𝟙 Y') y J) :
    ∃ s' : LB.Sec (LB.LinComb M φ ε), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (J), Good M z J →
      sval s' (r ≫ m) z J = sval s r z J := by
  have hinj : ∀ U : Y.Opens, Function.Injective (m.app U).hom := by
    intro U g g' h
    refine (hd U ((m.app U).hom g) fun i e => fn_ext fun y hy => ?_).unique rfl h.symm
    refine (gs_res (𝟙 Y') y e hy _).trans ((gs_pull (𝟙 Y') (t i) y (m ⁻¹ᵁ U) (e hy) _).trans
      ((gs_pull (𝟙 Y' ≫ t i) m y U (e hy) _).trans (Eq.trans ?_ (gs_pull (𝟙 Y') m y _ hy _).symm)))
    rw [Category.assoc, ht]
  have le : ∀ j : K → M.ι, m ⁻¹ᵁ LB.wchart M φ j ≤ LB.wchart M (fun k => m ≫ φ k) j := fun j y hy =>
    Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k
  have hex : ∀ j : K → M.ι, ∃ g : Γ(Y, LB.wchart M φ j),
      (m.app _).hom g = (Y'.presheaf.map (homOfLE (le j)).op).hom (s.f j) := fun j => by
    refine (hd _ _ fun i e => fn_ext fun y hy => ?_).exists
    choose J hJ using fun χ : Y' ⟶ X => exists_chart hM (χ y)
    have gJ : Good M y J := hJ
    refine (gs_res (𝟙 Y') y e hy _).trans ((gs_pull (𝟙 Y') (t i) y (m ⁻¹ᵁ LB.wchart M φ j) (e hy) _).trans ?_)
    rw [Category.id_comp]
    refine ((gs_res (t i) y (le j) (e hy) _).trans (sec_trans s (t i) y (le j (e hy)) (gJ.mem _ _))).trans
      (Eq.trans ?_ ((gs_res (𝟙 Y') y (le j) hy _).trans (sec_trans s (𝟙 Y') y (le j hy) (gJ.mem _ _))).symm)
    refine congrArg₂ (· * ·) (congrArg Units.val (Finset.prod_congr rfl fun k _ => ?_)) (hinv i y J gJ)
    exact congrArg (fun ψ : Y' ⟶ X => gm ψ y (M.U (j k) ⊓ M.U (J ψ)) (M.g (j k) (J ψ)) ^ ε k)
      (show t i ≫ m ≫ φ k = 𝟙 Y' ≫ m ≫ φ k by rw [reassoc_of% ht i, Category.id_comp])
  choose b hb using hex
  have v : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (j : K → M.ι), m (r z) ∈ LB.wchart M φ j →
      gs (r ≫ m) z _ (b j) = gs r z _ (s.f j) := fun Z r z j hj =>
    (gs_pull r m z _ hj _).symm.trans ((congrArg _ (hb j)).trans (gs_res r z (le j) hj _))
  refine ⟨⟨b, fun i j => hinj _ (fn_ext fun y hy => ?_)⟩, fun Z r z J hJ => ?_⟩
  · refine (gs_pull (𝟙 Y') m y _ hy _).trans (Eq.trans ?_ (gs_pull (𝟙 Y') m y _ hy _).symm)
    refine ((gs_res _ y _ hy _).trans (v _ (𝟙 Y') y i hy.1)).trans
      ((sec_trans s (𝟙 Y') y (le i hy.1) (le j hy.2)).trans (Eq.symm ?_))
    refine (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans (congrArg Units.val
      ((gm_linComb M φ ε _ y i j hy.1 hy.2).trans ?_))) ((gs_res _ y _ hy _).trans (v _ (𝟙 Y') y j hy.2)))
    simp only [trF, Category.assoc, Category.id_comp]
  · rw [sval_of _ (r ≫ m) z J (fun k => J (r ≫ m ≫ φ k)) (fun k => by rw [Category.assoc])]
    exact v Z r z _ (Set.mem_iInter.2 fun k => hJ (r ≫ m ≫ φ k))
