-- Prove2me | solution 1 for GlobalTheory.exists_lineBundle_of_normOne_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:17:49.854063+00:00
-- url     : https://prove2.me/submissions/5e07cc8e-3615-4b59-a07c-9e6744275b42

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_NormGlue_exists_generic
import Theorems.hex_8f.hex_44.Thm_GlobalTheory_NormGlue_preimage_nonempty
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_NormGlue_unit_eq_of_gm
import Theorems.hex_4e.hex_1c.Thm_GlobalTheory_NormGlue_mem_of_range
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_NormGlue_range_sub
import Theorems.hex_ef.hex_ec.Thm_GlobalTheory_NormGlue_valF_eq_of_gm
import Theorems.hex_06.hex_96.Thm_GlobalTheory_NormGlue_IntAt_mem
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_NormGlue_exists_ext
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_NormGlue_exists_coord
import Theorems.hex_c0.hex_de.Thm_GlobalTheory_jacobson_closedPoints_tools_int
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory
open NormGlue
namespace GlobalTheory
theorem _root_.solution : ∀ (X A₀ : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π], Geo.Tor.IsNormalScheme X → ∀ (a : A₀ ⟶ X) [IsOpenImmersion a] (L : LB A₀), L.IsLB → ∀ ν : Nrm L, IsNrm L ν → (∀ w : X, IsClosed ({w} : Set X) → ∃ (W : X.Opens) (W₀ : A₀.Opens) (gen₀ : LB.Gen (L.pull W₀.ι)), w ∈ W ∧ (W₀ : Set A₀).Nonempty ∧ gen₀.IsGen ∧ ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ W₀.toScheme), IntAt (W₀.ι ≫ a) W x → NormOne ν gen₀ x) → ∃ (M : LB X) (w : LB.Iso (M.pull a) L) (D : M.ι → A₀.Opens), M.IsLB ∧ w.IsGen ∧ (∀ i, (D i : Set A₀).Nonempty) ∧ ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ A₀) (i : M.ι) (j : L.ι), IntAt a (M.U i) x → Set.range x ⊆ L.U j → Set.range x ⊆ D i → ‖valF x _ (w.s (j, fun _ => i)).val‖ * ν p x j = 1 := by
  intro X A₀ _ π _ _ hX a _ L hL ν hν H
  obtain ⟨-, -, hJ, hcl, -⟩ := GlobalTheory.jacobson_closedPoints_tools_int X π
  choose W W₀ gn hW hW₀ hgen hn using fun i : {w : X // IsClosed ({w} : Set X)} => H i.1 i.2
  choose s hs hsn using fun i => exists_coord X A₀ π hX a L ν hν (W i) (W₀ i) (gn i) (hW₀ i) (hgen i) (hn i)
  obtain ⟨w₀, hw₀, -⟩ := hcl (genericPoint X) PEmpty (fun k => k.elim) ⊤ trivial
  haveI : Nonempty A₀ := ⟨(hW₀ ⟨w₀, hw₀⟩).some⟩
  haveI : IsIntegral A₀ := isIntegral_of_isOpenImmersion a
  obtain ⟨ξ, hξ⟩ := exists_generic A₀
  obtain ⟨j₀, hj₀⟩ := exists_chart hL ξ
  have hξW : ∀ i, a ξ ∈ W i := fun i => hξ _ (preimage_nonempty a ξ ⟨_, hW i⟩)
  have hξ₀ : ∀ i, ξ ∈ W₀ i := fun i => hξ _ (hW₀ i)
  have key : ∀ i i', ∃ g : Γ(X, W i ⊓ W i')ˣ,
      gm a ξ _ g = gm (𝟙 A₀) ξ _ (s i' j₀) * (gm (𝟙 A₀) ξ _ (s i j₀))⁻¹ := by
    intro i i'
    have hm : (𝟙 A₀ : A₀ ⟶ A₀) ξ ∈ (L.U j₀ ⊓ a ⁻¹ᵁ W i) ⊓ (L.U j₀ ⊓ a ⁻¹ᵁ W i') ⊓ (W₀ i ⊓ W₀ i') :=
      ⟨⟨⟨hj₀, hξW i⟩, hj₀, hξW i'⟩, hξ₀ i, hξ₀ i'⟩
    obtain ⟨g, hg⟩ := exists_ext X π hX a (W i ⊓ W i')
      ((L.U j₀ ⊓ a ⁻¹ᵁ W i) ⊓ (L.U j₀ ⊓ a ⁻¹ᵁ W i') ⊓ (W₀ i ⊓ W₀ i')) (fun t ht => ⟨ht.1.1.2, ht.1.2.2⟩)
      (fun _ => ⟨ξ, hm⟩)
      (Semi.res (inf_le_left.trans inf_le_right) (s i' j₀) * (Semi.res (inf_le_left.trans inf_le_left) (s i j₀))⁻¹)
      (by
        rintro p _ x ⟨b, hb, hc⟩ hx
        let z : Sp (PadicAlgCl p) := IsLocalRing.closedPoint _
        have hz := mem_of_range hx z
        have h₁ := hsn i p x j₀ ⟨b, hb, hc.1⟩ (range_sub z hz.1.1.1) (range_sub z hz.2.1)
        have h₂ := hsn i' p x j₀ ⟨b, hb, hc.2⟩ (range_sub z hz.1.1.1) (range_sub z hz.2.2)
        have e : valF x _ (Semi.res (inf_le_left.trans inf_le_right :
              (L.U j₀ ⊓ a ⁻¹ᵁ W i) ⊓ (L.U j₀ ⊓ a ⁻¹ᵁ W i') ⊓ (W₀ i ⊓ W₀ i') ≤ _) (s i' j₀) *
              (Semi.res (inf_le_left.trans inf_le_left) (s i j₀))⁻¹).val * valF x _ (s i j₀).val =
            valF x _ (s i' j₀).val := by
          apply (toStk z).injective
          rw [map_mul, toStk_valF x _ z hz, toStk_valF x _ z hz.1.1, toStk_valF x _ z hz.1.2, map_mul, map_inv,
            gm_res x z _ hz, gm_res x z _ hz, ← Units.val_mul, inv_mul_cancel_right]
        rw [← e, norm_mul, _root_.mul_assoc, h₁, _root_.mul_one] at h₂
        exact h₂)
    refine ⟨g, ?_⟩
    have := hg _ (𝟙 _) ξ hm
    rwa [Category.id_comp, map_mul, map_inv, gm_res _ ξ _ hm, gm_res _ ξ _ hm] at this
  choose g hg using key
  let M : LB X := ⟨_, W, g⟩
  have le : ∀ (j : L.ι) (I : PUnit → M.ι), L.U j ⊓ (M.pull a).U I ≤ L.U j ⊓ a ⁻¹ᵁ W (I PUnit.unit) :=
    fun j I t ht => ⟨ht.1, (mem_pull (L := M)).1 ht.2⟩
  refine ⟨M, ⟨fun q => Semi.res (le q.1 q.2) (s (q.2 PUnit.unit) q.1)⟩, W₀, ⟨?_, fun i => ?_, fun i j k => ?_⟩,
    ?_, hW₀, ?_⟩
  · exact hJ _ _ fun x hx => ⟨fun _ => trivial, fun _ => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨x, hx⟩, hW _⟩⟩
  · refine unit_eq_of_gm a ξ hξ fun hm => ?_
    rw [gm_res a ξ _ hm, map_one]
    exact (hg i i).trans (mul_inv_cancel _)
  · refine unit_eq_of_gm a ξ hξ fun hm => ?_
    rw [map_mul, gm_res a ξ _ hm, gm_res a ξ _ hm, gm_res a ξ _ hm]
    refine (congrArg₂ (· * ·) (hg i j) (hg j k)).trans (Eq.trans ?_ (hg i k).symm)
    rw [mul_comm, _root_.mul_assoc, inv_mul_cancel_left]
  · rintro ⟨j, I⟩ ⟨j', I'⟩
    refine unit_eq_of_gm (𝟙 A₀) ξ hξ fun hm => ?_
    refine ((gm_res _ ξ _ hm _).trans (gm_res _ ξ _ hm.1 _)).trans (Eq.trans ?_ ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (gm_div (M.pull a) L (𝟙 A₀) ξ (j, I) (j', I') hm)
        ((gm_res _ ξ _ hm _).trans (gm_res _ ξ _ hm.2 _)))).symm)
    have e := gm_pull_g M a (𝟙 A₀) ξ I I' hm.1.2 hm.2.2
    rw [Category.id_comp] at e
    have e' := e.trans (hg (I PUnit.unit) (I' PUnit.unit))
    have c := gm_cocycle hL (𝟙 A₀) ξ hm.1.1 hm.2.1 hj₀
    have e₁ := hs (I PUnit.unit) ξ j j₀ hm.1.1 hj₀ (hξW _)
    have e₂ := hs (I' PUnit.unit) ξ j' j₀ hm.2.1 hj₀ (hξW _)
    refine e₁.trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg (fun t => _ * t⁻¹) e') e₂).symm)
    have alg : ∀ {G : Type} [CommGroup G] (u v t c d : G), u * v = t → t * c = u * (d * c⁻¹)⁻¹ * (v * d) := by
      intro G _ u v t c d h
      rw [← h, mul_inv, inv_inv]
      simp [mul_comm, mul_left_comm, _root_.mul_assoc]
    exact alg _ _ _ _ _ c
  · intro p _ x i j hx hj hD
    let z : Sp (PadicAlgCl p) := IsLocalRing.closedPoint _
    have h₁ : x z ∈ L.U j ⊓ (M.pull a).U (fun _ => i) :=
      ⟨mem_of_range hj z, (mem_pull (L := M)).2 (IntAt_mem hx z)⟩
    rw [← hsn i p x j hx hj hD]
    exact congrArg (fun t => ‖t‖ * ν p x j) (valF_eq_of_gm z h₁ (le _ _ h₁) (gm_res x z _ h₁ _))
end GlobalTheory
