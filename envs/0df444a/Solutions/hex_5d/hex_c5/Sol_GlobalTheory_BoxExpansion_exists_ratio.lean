-- Prove2me | solution 1 for GlobalTheory.BoxExpansion.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:00:44.430319+00:00
-- url     : https://prove2.me/submissions/624afe94-d8bc-4829-a106-5eb328509cc3

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_BoxExpansion_pw_trans
import Theorems.hex_8f.hex_36.Thm_GlobalTheory_BoxExpansion_bw_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
variable {X X' Γ Γ' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {M : LB Γ} {M' : LB Γ'} {j : ℕ}
  {pr : Fin j → (X' ⟶ X)} {qr : Fin j → (Γ' ⟶ Γ)} {f₁ : Y ⟶ X} {f₂ : Y ⟶ Γ} {f₁' : Y' ⟶ X'} {f₂' : Y' ⟶ Γ'}
  {ρ : Fin j → (Y' ⟶ Y)}
namespace GlobalTheory.BoxExpansion
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (hM : M.IsLB) (hM' : M'.IsLB)
    (e₁ : ∀ i, f₁' ≫ pr i = ρ i ≫ f₁) (e₂ : ∀ i, f₂' ≫ qr i = ρ i ≫ f₂)
    {wA : LB.Iso L' (LB.LinComb L pr (fun _ => 1))} (hA : wA.IsGen)
    {wL : LB.Iso M' (LB.LinComb M qr (fun _ => 1))} (hG : wL.IsGen)
    {w : LB.Iso (L.pull f₁) (M.pull f₂)} (hw : w.IsGen) {w' : LB.Iso (L'.pull f₁') (M'.pull f₂')} (hw' : w'.IsGen) :
    ∃ u : Γ(Y', ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) (a : Fin j → L.ι) (a' : L'.ι) (b : Fin j → M.ι) (b' : M'.ι),
      (∀ i, pr i (f₁' (r z)) ∈ L.U (a i)) → f₁' (r z) ∈ L'.U a' → (∀ i, qr i (f₂' (r z)) ∈ M.U (b i)) →
      f₂' (r z) ∈ M'.U b' →
      bw wL (r ≫ f₂') z b b' * pw w' r z a' b' =
        gm r z ⊤ u * ((∏ i, pw w (r ≫ ρ i) z (a i) (b i)) * bw wA (r ≫ f₁') z a a') := by
  let I := ((Fin j → L.ι) × L'.ι) × ((Fin j → M.ι) × M'.ι)
  let W : I → Y'.Opens := fun p => f₁' ⁻¹ᵁ (LB.wchart L pr p.1.1 ⊓ L'.U p.1.2) ⊓ f₂' ⁻¹ᵁ (LB.wchart M qr p.2.1 ⊓ M'.U p.2.2)
  have m₁ : ∀ (y : Y') (a : L.ι) i, pr i (f₁' y) ∈ L.U a → f₁ (ρ i y) ∈ L.U a := fun y a i h =>
    (congrArg (fun g : Y' ⟶ X => g y ∈ L.U a) (e₁ i)).mp h
  have m₂ : ∀ (y : Y') (a : M.ι) i, qr i (f₂' y) ∈ M.U a → f₂ (ρ i y) ∈ M.U a := fun y a i h =>
    (congrArg (fun g : Y' ⟶ Γ => g y ∈ M.U a) (e₂ i)).mp h
  have l₃ : ∀ p : I, W p ≤ (M'.pull f₂').U (fun _ => p.2.2) ⊓ (L'.pull f₁').U (fun _ => p.1.2) := fun p y hy =>
    ⟨mem_pull.2 hy.2.2, mem_pull.2 hy.1.2⟩
  have l₄ : ∀ (p : I) i, W p ≤ ρ i ⁻¹ᵁ ((M.pull f₂).U (fun _ => p.2.1 i) ⊓ (L.pull f₁).U (fun _ => p.1.1 i)) :=
    fun p i y hy => ⟨mem_pull.2 (m₂ y _ i (Set.mem_iInter.1 hy.2.1 i)), mem_pull.2 (m₁ y _ i (Set.mem_iInter.1 hy.1.1 i))⟩
  let θ : ∀ (Z : Scheme.{0}) (_ : Z ⟶ Y') (z : Z), I → (Z.presheaf.stalk z)ˣ := fun Z r z p =>
    bw wL (r ≫ f₂') z p.2.1 p.2.2 * pw w' r z p.1.2 p.2.2 *
      ((∏ i, pw w (r ≫ ρ i) z (p.1.1 i) (p.2.1 i)) * bw wA (r ≫ f₁') z p.1.1 p.1.2)⁻¹
  obtain ⟨u, hu⟩ : ∃ u : ∀ p, Γ(Y', W p)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) p, r z ∈ W p →
      gm r z (W p) (u p) = θ Z r z p := by
    refine ⟨fun p => res inf_le_right (pullU f₂' (LB.wchart M qr p.2.1 ⊓ M'.U p.2.2) (wL.s (p.2.1, p.2.2))) *
      res (l₃ p) (w'.s (fun _ => p.2.2, fun _ => p.1.2)) *
      ((∏ i, res (l₄ p i) (pullU (ρ i) ((M.pull f₂).U (fun _ => p.2.1 i) ⊓ (L.pull f₁).U (fun _ => p.1.1 i))
        (w.s (fun _ => p.2.1 i, fun _ => p.1.1 i)))) *
       res inf_le_left (pullU f₁' (LB.wchart L pr p.1.1 ⊓ L'.U p.1.2) (wA.s (p.1.1, p.1.2))))⁻¹, fun Z r z p hz => ?_⟩
    rw [map_mul, map_mul, map_inv, map_mul, map_prod]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ((gm_res r z _ hz _).trans (gm_pull r f₂' z _ hz.2 _))
      (gm_res r z _ hz _)) (congrArg (·⁻¹) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ =>
        (gm_res r z _ hz _).trans (gm_pull r (ρ i) z _ (l₄ p i hz) _))
        ((gm_res r z _ hz _).trans (gm_pull r f₁' z _ hz.1 _))))
  have hθ : ∀ (y : Y') (p q : I), y ∈ W p → y ∈ W q → θ _ (𝟙 Y') y p = θ _ (𝟙 Y') y q := by
    intro y p q hp hq
    have t₁ := bw_trans hG (𝟙 Y' ≫ f₂') y (a := p.2.1) (a' := q.2.1) (b := p.2.2) (b' := q.2.2)
      (Set.mem_iInter.1 hp.2.1) (Set.mem_iInter.1 hq.2.1) hp.2.2 hq.2.2
    have t₂ := bw_trans hA (𝟙 Y' ≫ f₁') y (a := p.1.1) (a' := q.1.1) (b := p.1.2) (b' := q.1.2)
      (Set.mem_iInter.1 hp.1.1) (Set.mem_iInter.1 hq.1.1) hp.1.2 hq.1.2
    have t₃ := pw_trans hw' (𝟙 Y') y (j₁ := p.1.2) (j₁' := q.1.2) (j₂ := p.2.2) (j₂' := q.2.2) hp.1.2 hq.1.2 hp.2.2 hq.2.2
    have t₄ := fun i => pw_trans hw (𝟙 Y' ≫ ρ i) y (j₁ := p.1.1 i) (j₁' := q.1.1 i) (j₂ := p.2.1 i) (j₂' := q.2.1 i)
      (m₁ y _ i (Set.mem_iInter.1 hp.1.1 i)) (m₁ y _ i (Set.mem_iInter.1 hq.1.1 i))
      (m₂ y _ i (Set.mem_iInter.1 hp.2.1 i)) (m₂ y _ i (Set.mem_iInter.1 hq.2.1 i))
    simp only [θ]
    rw [t₁, t₂, t₃, Finset.prod_congr rfl fun i _ => t₄ i]
    simp only [Category.assoc, e₁, e₂, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  obtain ⟨s, hs⟩ := glue_unit ⊤ W (fun _ => le_top) (fun y _ => by
      choose a ha using fun i => exists_chart hL (pr i (f₁' y))
      choose b hb using fun i => exists_chart hM (qr i (f₂' y))
      obtain ⟨a', ha'⟩ := exists_chart hL' (f₁' y)
      obtain ⟨b', hb'⟩ := exists_chart hM' (f₂' y)
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨((a, a'), (b, b')), ⟨Set.mem_iInter.2 ha, ha'⟩, Set.mem_iInter.2 hb, hb'⟩) u
    (fun p q y hy => (hu _ _ y p hy.1).trans ((hθ y p q hy.1 hy.2).trans (hu _ _ y q hy.2).symm))
  refine ⟨s, fun Z r z a a' b b' ha ha' hb hb' => ?_⟩
  have hz : r z ∈ W ((a, a'), (b, b')) := ⟨⟨Set.mem_iInter.2 ha, ha'⟩, Set.mem_iInter.2 hb, hb'⟩
  have := (gm_res r z le_top hz s).symm.trans ((congrArg (gm r z _) (hs ((a, a'), (b, b')))).trans (hu Z r z _ hz))
  rw [this]
  exact (inv_mul_cancel_right _ _).symm
end GlobalTheory.BoxExpansion
