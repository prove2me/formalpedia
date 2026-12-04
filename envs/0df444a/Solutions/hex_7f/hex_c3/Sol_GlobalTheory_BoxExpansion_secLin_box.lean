-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.secLin_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:37:41.596153+00:00
-- url     : https://prove2.me/submissions/7c902130-9d3d-4aee-a233-3d31c4b1064c

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Theorems.hex_11.hex_2a.Thm_GlobalTheory_BoxExpansion_secLin_val
import Theorems.hex_fc.hex_cf.Thm_GlobalTheory_BoxExpansion_constVal_eq
import Theorems.hex_5f.hex_37.Thm_GlobalTheory_BoxExpansion_prod_sum_reindex
import Theorems.hex_b1.hex_b0.Thm_GlobalTheory_FieldBaseChange_secLin_iff_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
variable {F : Type} [CommRing F] {j : ℕ} {n : Fin j → ℕ} {N : ℕ} (e : Fin N ≃ ∀ i, Fin (n i)) (C : F)
  (c : ∀ i, Fin (n i) → F)
namespace GlobalTheory.BoxExpansion
theorem _root_.solution {X X' Y Y' B B' : Scheme.{0}} {M : LB X} {M' : LB X'} (hM : M.IsLB) (hM' : M'.IsLB)
    {pr : Fin j → (X' ⟶ X)} (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) {K : Type} [Fintype K] {ε : K → ℤ}
    {φ' : K → (Y' ⟶ X')} {φ : Fin j → K → (Y ⟶ X)} {ψ' : K → (B' ⟶ X')} {ψ : Fin j → K → (B ⟶ X)}
    {p : Fin j → (Y' ⟶ Y)} {q : Fin j → (B' ⟶ B)} {h' : Y' ⟶ B'} {h : Y ⟶ B}
    {π' : Y' ⟶ Spec (CommRingCat.of F)} {π : Y ⟶ Spec (CommRingCat.of F)}
    (e₁ : ∀ a, φ' a = h' ≫ ψ' a) (e₂ : ∀ i, h' ≫ q i = p i ≫ h) (e₃ : ∀ i, p i ≫ π = π')
    (S S₁ : LB.Sec (LB.LinComb M' φ' ε)) (s : ∀ i, LB.Sec (LB.LinComb M (φ i) ε))
    (f : ∀ i, Fin (n i) → LB.Sec (LB.LinComb M (ψ i) ε)) (f' : Fin N → LB.Sec (LB.LinComb M' ψ' ε))
    (hS₁ : ∀ jj, S₁.f jj = resTop _ (scal π' C) * S.f jj)
    (hS : ∀ y J J', Good M y J → Good M' y J' →
      (∏ a, bw w (𝟙 Y' ≫ φ' a) y (fun i => J ((𝟙 Y' ≫ φ' a) ≫ pr i)) (J' (𝟙 Y' ≫ φ' a)) ^ ε a).val *
        sval S (𝟙 Y') y J' = ∏ i, sval (s i) (𝟙 Y' ≫ p i) y J)
    (hf : ∀ l y J J', Good M y J → Good M' y J' →
      (∏ a, bw w (h' ≫ ψ' a) y (fun i => J ((h' ≫ ψ' a) ≫ pr i)) (J' (h' ≫ ψ' a)) ^ ε a).val *
        sval (f' l) h' y J' = ∏ i, sval (f i (e l i)) (h' ≫ q i) y J)
    (hs : ∀ i, GeneratorPullback.SecLin M (φ i) ε (s i) (ψ i) ε (f i) h (fun a => scal π (c i a))) :
    GeneratorPullback.SecLin M' φ' ε S₁ ψ' ε f' h' (fun l => scal π' (C * ∏ i, c i (e l i))) := by
  refine (secLin_iff_val hM' _ _ _ _).2 fun y J' hJ' => ?_
  choose J hJ using fun χ : Y' ⟶ X => exists_chart hM (χ y)
  have hJ : Good M y J := hJ
  have a₁ := hS y J J' hJ hJ'
  have a₂ := fun l => hf l y J J' hJ hJ'
  have a₃ := fun i => secLin_val (hs i) (p i) y hJ
  have a₄ : sval S₁ (𝟙 Y') y J' = constHomVal π' y C * sval S (𝟙 Y') y J' := by
    have hm := hJ'.mem φ' (𝟙 Y')
    refine (congrArg (gs (𝟙 Y') y _) (hS₁ _)).trans ((gs_mul _ y _ hm _ _).trans (congrArg (· * _) ?_))
    exact (gs_const π' _ y _ hm C).trans (by rw [Category.id_comp, constVal_eq])
  simp only [Category.id_comp, gs_scal, e₃, constVal_eq, e₁, e₂] at a₁ a₂ a₃ ⊢
  refine (Units.mul_right_inj (∏ a, bw w (h' ≫ ψ' a) y (fun i => J ((h' ≫ ψ' a) ≫ pr i)) (J' (h' ≫ ψ' a)) ^ ε a)).1 ?_
  rw [a₄, mul_left_comm, a₁, Finset.mul_sum, Finset.prod_congr rfl fun i _ => a₃ i, ← prod_sum_reindex _ e]
  exact Finset.sum_congr rfl fun l _ => by rw [← a₂ l, mul_left_comm]
end GlobalTheory.BoxExpansion
