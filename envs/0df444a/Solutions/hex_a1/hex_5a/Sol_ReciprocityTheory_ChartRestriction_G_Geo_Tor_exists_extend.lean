-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:35:26.459893+00:00
-- url     : https://prove2.me/submissions/90666830-d7cf-4d70-9e4f-ee0ca198e786

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Theorems.hex_aa.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_loc_surj
import Theorems.hex_31.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_loc_ker
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_72.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_stalkMap
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (Sg : Submonoid S) [IsLocalization Sg T] {X X' : Scheme.{0}}
  {p : X ⟶ Sp S} {p' : X' ⟶ Sp T} {φ : X' ⟶ X} (H : IsPullback φ p' p (spMap (algebraMap S T)))
include H
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution [CompactSpace X] [IsSeparated p] {L : LB X} {L' : LB X'} (hL : L.IsLB) (hL' : L'.IsLB)
    {w : LB.Iso L' (L.pull φ)} (hw : PGen w) (τ : LB.Sec L') : ∃ s ∈ Sg, ∃ σ : LB.Sec L, ∀ z j k, φ z ∈ L.U j → z ∈ L'.U k →
      gs φ z _ (σ.f j) = cst (φ ≫ p) z s * ((gw w (𝟙 X') z j k).val * gs (𝟙 X') z _ (τ.f k)) := by
  classical
  have : IsSeparated (terminal.from X) := by rw [← terminal.comp_from p]; infer_instance
  have tr : ∀ (y : X') j j' k k', φ y ∈ L.U j → φ y ∈ L.U j' → y ∈ L'.U k → y ∈ L'.U k' →
      (gw w (𝟙 X') y j k).val * gs (𝟙 X') y _ (τ.f k) =
        (gm φ y _ (L.g j j')).val * ((gw w (𝟙 X') y j' k').val * gs (𝟙 X') y _ (τ.f k')) := fun y j j' k k' a b c d => by
    have := hw _ (𝟙 X') y j j' k k' a b c d
    rw [Category.id_comp] at this
    rw [this, gs_compat τ (𝟙 X') y c d, ← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul,
      mul_right_comm, inv_mul_cancel_right]
  choose j hj using fun x : X => exists_chart hL x
  choose V hV hxV hle using fun x : X => exists_isAffineOpen_mem_and_subset (hj x)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X)) (fun x => (V x).isOpen)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  have cov : ∀ x, ∃ a : F, x ∈ V a := fun x => by
    obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ x)); exact ⟨⟨a, ha⟩, h⟩
  have up : ∀ a : F, ∃ t : Γ(X', φ ⁻¹ᵁ V a), ∀ z k, φ z ∈ V a → z ∈ L'.U k →
      gs (𝟙 X') z _ t = (gw w (𝟙 X') z (j a) k).val * gs (𝟙 X') z _ (τ.f k) := fun a => by
    have le : ∀ k, φ ⁻¹ᵁ V a ⊓ L'.U k ≤ (L.pull φ).U (fun _ => j a) ⊓ L'.U k := fun k y hy =>
      ⟨mem_pull.2 (hle a hy.1), hy.2⟩
    obtain ⟨u, hu⟩ : ∃ u : ∀ k, Γ(X', φ ⁻¹ᵁ V a ⊓ L'.U k), ∀ z k, z ∈ φ ⁻¹ᵁ V a ⊓ L'.U k →
        gs (𝟙 X') z _ (u k) = (gw w (𝟙 X') z (j a) k).val * gs (𝟙 X') z _ (τ.f k) :=
      ⟨fun k => (res (le k) (w.s (fun _ => j a, k))).val * resG X' inf_le_right (τ.f k), fun z k hz =>
        (gs_mul _ z _ hz _ _).trans (congrArg₂ (· * ·) ((gs_unit _ z _ hz _).trans (congrArg Units.val
          (gm_res _ z (le k) hz _))) (gs_res _ z _ hz _))⟩
    obtain ⟨t, ht, -⟩ := X'.sheaf.existsUnique_gluing' (fun k => φ ⁻¹ᵁ V a ⊓ L'.U k) (φ ⁻¹ᵁ V a)
      (fun k => homOfLE inf_le_left) (fun y hy => by
        obtain ⟨k, hk⟩ := exists_chart hL' y
        exact Opens.mem_iSup.2 ⟨k, hy, hk⟩) u
      (fun k k' => fn_ext (V := (φ ⁻¹ᵁ V a ⊓ L'.U k) ⊓ (φ ⁻¹ᵁ V a ⊓ L'.U k')) fun y hy => by
        refine (gs_res (𝟙 X') y inf_le_left hy _).trans (Eq.trans ?_ (gs_res (𝟙 X') y inf_le_right hy _).symm)
        rw [hu y k hy.1, hu y k' hy.2, tr y _ _ k k' (hle a hy.1.1) (hle a hy.1.1) hy.1.2 hy.2.2,
          gm_self hL φ y (hle a hy.1.1), Units.val_one, _root_.one_mul])
    refine ⟨t, fun z k h₁ h₂ => ?_⟩
    have hz : (𝟙 X' : X' ⟶ X') z ∈ φ ⁻¹ᵁ V a ⊓ L'.U k := ⟨h₁, h₂⟩
    exact (gs_res _ z inf_le_left hz t).symm.trans ((congrArg (gs _ z _) (ht k)).trans (hu z k hz))
  choose t ht using up
  choose s hs y hy using fun a : F => loc_surj Sg H (hV a) (t a)
  let y₁ : ∀ a : F, Γ(X, V a) := fun a => constFn p _ (∏ b ∈ Finset.univ.erase a, s b) * y a
  have hy₁ : ∀ (a : F) z k, φ z ∈ V a → z ∈ L'.U k → gs φ z _ (y₁ a) =
      cst (φ ≫ p) z (∏ b, s b) * ((gw w (𝟙 X') z (j a) k).val * gs (𝟙 X') z _ (τ.f k)) := fun a z k h₁ h₂ => by
    rw [gs_mul φ z _ h₁, gs_constFn p _ φ z h₁, hy a z h₁, ht a z k h₁ h₂, ← _root_.mul_assoc, ← cst_mul,
      Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
  have le₂ : ∀ a b : F, V a ⊓ V b ≤ L.U (j a) ⊓ L.U (j b) := fun a b x hx => ⟨hle a hx.1, hle b hx.2⟩
  have dv : ∀ (a b : F) {Z : Scheme.{0}} (r : Z ⟶ X) (z : Z), r z ∈ V a ⊓ V b →
      gs r z (V a ⊓ V b) (resG X inf_le_left (y₁ a) - resG X (le₂ a b) (L.g (j a) (j b)).val * resG X inf_le_right (y₁ b)) =
        gs r z _ (y₁ a) - (gm r z _ (L.g (j a) (j b))).val * gs r z _ (y₁ b) := fun a b Z r z hz => by
    rw [← gs_res r z inf_le_left hz, ← gs_res r z inf_le_right hz, ← gs_unit r z _ (le₂ a b hz), ← gs_res r z (le₂ a b) hz,
      ← gs_mul r z _ hz]
    simp only [gs_eq r z _ hz, map_sub]
  choose s' hs' hk using fun ab : F × F => loc_ker Sg H ((hV ab.1).inf (hV ab.2)) _ fun z hz => by
    obtain ⟨k, hk⟩ := exists_chart hL' z
    rw [dv ab.1 ab.2 φ z hz, hy₁ _ z k hz.1 hk, hy₁ _ z k hz.2 hk, tr z _ _ k k (hle _ hz.1) (hle _ hz.2) hk hk, mul_left_comm,
      sub_self]
  have cmp : ∀ (a b : F) x, x ∈ V a → x ∈ V b → cst p x (∏ ab, s' ab) * gs (𝟙 X) x _ (y₁ a) =
      (gm (𝟙 X) x _ (L.g (j a) (j b))).val * (cst p x (∏ ab, s' ab) * gs (𝟙 X) x _ (y₁ b)) := fun a b x ha hb => by
    have e := hk (a, b) x ⟨ha, hb⟩
    rw [dv a b (𝟙 X) x ⟨ha, hb⟩, mul_sub, sub_eq_zero] at e
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (a, b)), cst_mul, _root_.mul_assoc, e]
    ring
  have glue : ∀ i, ∃ q : Γ(X, L.U i), ∀ (a : F) x, x ∈ L.U i → x ∈ V a → gs (𝟙 X) x _ q =
      (gm (𝟙 X) x _ (L.g i (j a))).val * (cst p x (∏ ab, s' ab) * gs (𝟙 X) x _ (y₁ a)) := fun i => by
    have le : ∀ a : F, L.U i ⊓ V a ≤ L.U i ⊓ L.U (j a) := fun a x hx => ⟨hx.1, hle a hx.2⟩
    obtain ⟨u, hu⟩ : ∃ u : ∀ a : F, Γ(X, L.U i ⊓ V a), ∀ (a : F) x, x ∈ L.U i ⊓ V a → gs (𝟙 X) x _ (u a) =
        (gm (𝟙 X) x _ (L.g i (j a))).val * (cst p x (∏ ab, s' ab) * gs (𝟙 X) x _ (y₁ a)) :=
      ⟨fun a => resG X (le a) (L.g i (j a)).val * (constFn p _ (∏ ab, s' ab) * resG X inf_le_right (y₁ a)), fun a x hx => by
        rw [gs_mul _ x _ hx, gs_mul _ x _ hx, gs_res _ x _ hx, gs_res _ x _ hx, gs_unit _ x _ (le a hx),
          gs_constFn p _ _ x hx, Category.id_comp]⟩
    obtain ⟨q, hq, -⟩ := X.sheaf.existsUnique_gluing' (fun a : F => L.U i ⊓ V a) (L.U i) (fun a => homOfLE inf_le_left)
      (fun x hx => by
        obtain ⟨a, ha⟩ := cov x
        exact Opens.mem_iSup.2 ⟨a, hx, ha⟩) u
      (fun a b => fn_ext (V := (L.U i ⊓ V a) ⊓ (L.U i ⊓ V b)) fun x hx => by
        refine (gs_res (𝟙 X) x inf_le_left hx _).trans (Eq.trans ?_ (gs_res (𝟙 X) x inf_le_right hx _).symm)
        rw [hu a x hx.1, hu b x hx.2, cmp a b x hx.1.2 hx.2.2, ← _root_.mul_assoc, ← Units.val_mul,
          gm_cocycle hL (𝟙 X) x hx.1.1 (hle a hx.1.2) (hle b hx.2.2)])
    refine ⟨q, fun a x h₁ h₂ => ?_⟩
    have hz : (𝟙 X : X ⟶ X) x ∈ L.U i ⊓ V a := ⟨h₁, h₂⟩
    exact (gs_res _ x inf_le_left hz q).symm.trans ((congrArg (gs _ x _) (hq a)).trans (hu a x hz))
  choose q hq using glue
  refine ⟨(∏ ab, s' ab) * ∏ b, s b, Sg.mul_mem (Sg.prod_mem fun _ _ => hs' _) (Sg.prod_mem fun _ _ => hs _),
    ⟨q, fun i i' => fn_ext fun x hx => ?_⟩, fun z i k h₁ h₂ => ?_⟩
  · obtain ⟨a, ha⟩ := cov x
    rw [gs_res _ x _ hx, gs_mul _ x _ hx, gs_res _ x _ hx, gs_unit _ x _ hx, hq i a x hx.1 ha, hq i' a x hx.2 ha,
      ← gm_cocycle hL (𝟙 X) x hx.1 hx.2 (hle a ha), Units.val_mul, _root_.mul_assoc]
  · obtain ⟨a, ha⟩ := cov (φ z)
    have hm : φ z ∈ L.U i ⊓ L.U (j a) := ⟨h₁, hle a ha⟩
    show gs φ z _ (q i) = _
    rw [gs_stalkMap φ z _ h₁, hq i a _ h₁ ha, map_mul, map_mul, cst_stalkMap, ← gs_stalkMap φ z _ ha, ← gs_unit (𝟙 X) (φ z) _ hm,
      ← gs_stalkMap φ z _ hm, gs_unit φ z _ hm, hy₁ a z k ha h₂, tr z i (j a) k k h₁ (hle a ha) h₂ h₂, cst_mul]
    ring
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
