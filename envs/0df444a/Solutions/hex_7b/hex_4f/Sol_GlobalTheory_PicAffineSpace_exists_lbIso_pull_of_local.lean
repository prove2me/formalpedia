-- Prove2me | solution 1 for GlobalTheory.PicAffineSpace.exists_lbIso_pull_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:25.686186+00:00
-- url     : https://prove2.me/submissions/fb07a332-dbd1-4864-a892-70bf4b719d07

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqueFactorizationMonoidAddMonoidAlgebraOfFree
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_25.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLbIsoPullAffineSpace
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PicAffineSpace
variable {X Y : Scheme.{0}}
namespace GlobalTheory.PicAffineSpace
theorem _root_.solution (p : Y ⟶ X) (e : X ⟶ Y) (he : e ≫ p = 𝟙 X) {N : LB Y} (hN : N.IsLB)
    (hu : ∀ V : X.Opens, IsAffineOpen V → ∀ u : Γ(Y, p ⁻¹ᵁ V)ˣ, ∃ v : Γ(X, V)ˣ, u = pullU p V v)
    (hl : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : ∀ i, Γ(Y, p ⁻¹ᵁ U ⊓ N.U i)ˣ,
      ∀ (Z : Scheme.{0}) (f : Z ⟶ Y) (z : Z) (i j : N.ι), p (f z) ∈ U → f z ∈ N.U i → f z ∈ N.U j →
        gm f z _ (s i) = gm f z _ (N.g i j) * gm f z _ (s j)) :
    ∃ N₀ : LB X, N₀.IsLB ∧ LBIso N (N₀.pull p) := by
  choose U hU s hs using hl
  have hep : ∀ x : X, p (e x) = x := fun x => congrArg (fun q => q x) he
  have base : ∀ (W : X.Opens) (u : Γ(Y, p ⁻¹ᵁ W)ˣ) (Z : Scheme.{0}) (f : Z ⟶ Y) (z : Z), p (f z) ∈ W →
      gm ((f ≫ p) ≫ e) z _ u = gm f z _ u := by
    intro W u Z f z hz
    obtain ⟨V, hV, hx, hVW⟩ : ∃ V : X.Opens, IsAffineOpen V ∧ p (f z) ∈ V ∧ V ≤ W := by
      obtain ⟨_, ⟨V, hV, rfl⟩, hx, hVW⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open hz W.isOpen
      exact ⟨V, hV, hx, hVW⟩
    obtain ⟨v, hv⟩ := hu V hV (res (p.preimage_mono hVW) u)
    have hx' : p (((f ≫ p) ≫ e) z) ∈ V := (congrArg (· ∈ V) (hep (p (f z)))).mpr hx
    rw [← gm_res f z (p.preimage_mono hVW) hx, ← gm_res _ z (p.preimage_mono hVW) hx', hv,
      gm_pull _ _ _ _ hx, gm_pull _ _ _ _ hx', Category.assoc, he, Category.comp_id]
  have quot : ∀ x y : X, ∃ h : Γ(Y, p ⁻¹ᵁ (U x ⊓ U y))ˣ, ∀ (Z : Scheme.{0}) (f : Z ⟶ Y) (z : Z) (i : N.ι),
      p (f z) ∈ U x → p (f z) ∈ U y → f z ∈ N.U i →
        gm f z _ h = gm f z _ (s y i) * (gm f z _ (s x i))⁻¹ := by
    intro x y
    let W : N.ι → Y.Opens := fun i => p ⁻¹ᵁ (U x ⊓ U y) ⊓ N.U i
    have l₁ : ∀ i, W i ≤ p ⁻¹ᵁ U x ⊓ N.U i := fun i _ hz => ⟨hz.1.1, hz.2⟩
    have l₂ : ∀ i, W i ≤ p ⁻¹ᵁ U y ⊓ N.U i := fun i _ hz => ⟨hz.1.2, hz.2⟩
    have v : ∀ (Z : Scheme.{0}) (f : Z ⟶ Y) (z : Z) (i : N.ι), f z ∈ W i →
        gm f z (W i) (res (l₂ i) (s y i) * (res (l₁ i) (s x i))⁻¹) =
          gm f z _ (s y i) * (gm f z _ (s x i))⁻¹ := fun Z f z i hz => by
      rw [map_mul, map_inv, gm_res f z _ hz, gm_res f z _ hz]
    obtain ⟨h, hh⟩ := glue_unit (p ⁻¹ᵁ (U x ⊓ U y)) W (fun _ => inf_le_left) (fun z hz => by
        obtain ⟨i, hi⟩ := exists_chart hN z
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hz, hi⟩)
      (fun i => res (l₂ i) (s y i) * (res (l₁ i) (s x i))⁻¹) (fun i j z hz => by
        rw [v _ _ z i hz.1, v _ _ z j hz.2, hs x _ (𝟙 Y) z i j hz.1.1.1 hz.1.2 hz.2.2,
          hs y _ (𝟙 Y) z i j hz.1.1.2 hz.1.2 hz.2.2, mul_inv, _root_.mul_mul_mul_comm, mul_inv_cancel,
          _root_.one_mul])
    refine ⟨h, fun Z f z i hx hy hi => ?_⟩
    have hz : f z ∈ W i := ⟨⟨hx, hy⟩, hi⟩
    rw [← v Z f z i hz, ← hh i, gm_res f z _ hz]
  choose h hh using quot
  have l : ∀ x y, U x ⊓ U y ≤ e ⁻¹ᵁ (p ⁻¹ᵁ (U x ⊓ U y)) := fun x y z hz =>
    (congrArg (· ∈ U x ⊓ U y) (hep z)).mpr hz
  let N₀ : LB X := ⟨X, U, fun x y => res (l x y) (pullU e _ (h x y))⟩
  have g₀ : ∀ (Z : Scheme.{0}) (f : Z ⟶ X) (z : Z) (x y : X), f z ∈ U x → f z ∈ U y →
      gm f z (U x ⊓ U y) (N₀.g x y) = gm (f ≫ e) z _ (h x y) := fun Z f z x y hx hy =>
    (gm_res f z (l x y) ⟨hx, hy⟩ _).trans (gm_pull f e z _ (l x y ⟨hx, hy⟩) _)
  have coc : ∀ (z : X) (a b c : X), z ∈ U a → z ∈ U b → z ∈ U c →
      gm (𝟙 X) z (U a ⊓ U b) (N₀.g a b) * gm (𝟙 X) z (U b ⊓ U c) (N₀.g b c) =
        gm (𝟙 X) z (U a ⊓ U c) (N₀.g a c) := by
    intro z a b c ha hb hc
    obtain ⟨i, hi⟩ := exists_chart hN (e z)
    have m : ∀ d, z ∈ U d → p ((𝟙 X ≫ e) z) ∈ U d := fun d hd => (congrArg (· ∈ U d) (hep z)).mpr hd
    rw [g₀ _ _ z a b ha hb, g₀ _ _ z b c hb hc, g₀ _ _ z a c ha hc,
      hh a b _ _ z i (m a ha) (m b hb) hi, hh b c _ _ z i (m b hb) (m c hc) hi,
      hh a c _ _ z i (m a ha) (m c hc) hi, mul_comm, _root_.mul_assoc, inv_mul_cancel_left]
  refine ⟨N₀, ⟨top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hU x⟩,
    fun a => unit_ext fun z hz => ?_, fun a b c => unit_ext fun z hz => ?_⟩, ?_⟩
  · rw [gm_res _ z _ hz, map_one]
    exact mul_eq_left.1 (coc z a a a hz hz hz)
  · exact (map_mul _ _ _).trans ((congrArg₂ (· * ·) (gm_res _ z _ hz _) (gm_res _ z _ hz _)).trans
      ((coc z a b c hz.1.1 hz.1.2 hz.2).trans (gm_res _ z _ hz _).symm))
  · have lw : ∀ (J : (N₀.pull p).ι) (k : N.ι), (N₀.pull p).U J ⊓ N.U k ≤ p ⁻¹ᵁ U (J PUnit.unit) ⊓ N.U k :=
      fun J k z hz => ⟨mem_pull.1 hz.1, hz.2⟩
    refine ⟨⟨fun q => (res (lw q.1 q.2) (s (q.1 PUnit.unit) q.2))⁻¹⟩, (isGen_iff _).2 ?_⟩
    intro Z f z x y k k' hx hy hk hk'
    have w : ∀ (a : X) (i : N.ι), p (f z) ∈ U a → f z ∈ N.U i →
        gw (L := N₀) (⟨fun q => (res (lw q.1 q.2) (s (q.1 PUnit.unit) q.2))⁻¹⟩ : LB.Iso N (N₀.pull p)) f z a i =
          (gm f z _ (s a i))⁻¹ := fun a i ha hi =>
      (map_inv _ _).trans (congrArg (·⁻¹) (gm_res f z (lw (fun _ => a) i) ⟨mem_pull.2 ha, hi⟩ _))
    have e₁ := (g₀ Z (f ≫ p) z x y hx hy).trans ((base (U x ⊓ U y) _ Z f z ⟨hx, hy⟩).trans (hh x y Z f z k hx hy hk))
    rw [w x k hx hk, w y k' hy hk']
    refine Eq.trans ?_ (congrArg (fun t => t * _ * _) e₁).symm
    rw [hs y Z f z k k' hy hk hk']
    have grp : ∀ {G : Type} [CommGroup G] (a b c : G), a⁻¹ = b * c * a⁻¹ * b⁻¹ * c⁻¹ := fun a b c => by
      rw [_root_.mul_assoc, ← mul_inv, mul_right_comm, mul_inv_cancel, _root_.one_mul]
    exact grp _ _ _
end GlobalTheory.PicAffineSpace
