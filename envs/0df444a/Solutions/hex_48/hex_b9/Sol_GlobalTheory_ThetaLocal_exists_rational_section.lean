-- Prove2me | solution 1 for GlobalTheory.ThetaLocal.exists_rational_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:16:23.203632+00:00
-- url     : https://prove2.me/submissions/c7d1efbc-1267-4591-83c8-c31464cbf134

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalSectionNeZeroOnFibres
import Theorems.hex_ba.hex_d1.Thm_GlobalTheory_ThetaLocal_exists_push
import Theorems.hex_3d.hex_b1.Thm_GlobalTheory_ThetaLocal_exists_basicOpen_theta
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_NormGlue_exists_generic
import Theorems.hex_0f.hex_b8.Thm_GlobalTheory_NormGlue_image_le
import Theorems.hex_4e.hex_1c.Thm_GlobalTheory_NormGlue_mem_of_range
import Theorems.hex_8f.hex_44.Thm_GlobalTheory_NormGlue_preimage_nonempty
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_NormGlue_range_sub
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_NormGlue_unit_eq_of_gm
import Theorems.hex_5f.hex_23.Thm_GlobalTheory_ZJ_AddExt_isPullback_a
import Theorems.hex_9e.hex_82.Thm_GlobalTheory_ZJ_Core_isIntegral_G
import Theorems.hex_38.hex_ae.Thm_GlobalTheory_ZJ_Core_isOpenImmersion_a
import Theorems.hex_b4.hex_c5.Thm_GlobalTheory_ZJ_Core_isPullback_a
import Theorems.hex_88.hex_96.Thm_GlobalTheory_ZJ_Core_nonempty_A
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7f.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_isGen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem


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
open GlobalTheory.ThetaLocal
open NormGlue
namespace GlobalTheory.ThetaLocal
theorem _root_.solution {C : Core} (T : C.Theta) (Om : Set C.G.toScheme) (ν) (hν : T.Norms Om ν)
    (M : LB C.G.toScheme) (w : LB.Iso (M.pull C.a) T.L.L) (D : M.ι → C.A.left.Opens) (hw : w.IsGen)
    (hD : ∀ i, (D i : Set C.A.left).Nonempty)
    (hn : ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ C.A.left) (i : M.ι) (j : T.L.L.ι),
      IntAt C.a (M.U i) x → Set.range x ⊆ T.L.L.U j → Set.range x ⊆ D i →
      ‖valF x _ (w.s (j, fun _ => i)).val‖ * ν p x j = 1) :
    ∃ (E : M.ι → C.G.toScheme.Opens) (t : ∀ i, Γ(C.G.toScheme, E i)ˣ), (∀ i, E i ≤ M.U i) ∧
      (∀ i, (M.U i : Set C.G.toScheme).Nonempty → (E i : Set C.G.toScheme).Nonempty) ∧
      (∀ i k (Y : Scheme.{0}) (r : Y ⟶ C.G.toScheme) (y : Y), r y ∈ E i → r y ∈ E k →
        gm r y _ (t i) = gm r y _ (M.g i k) * gm r y _ (t k)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (y : Sp (PadicAlgCl p) ⟶ C.Z), ∃ δ : ℝ, 0 < δ ∧
        ∀ (b : Sp (OO p) ⟶ C.G.toScheme) (i : M.ι), (gPt p ≫ b) ≫ C.GG.hom = y → b (cPt p) ∈ M.U i →
          Set.range (gPt p ≫ b) ⊆ E i →
          ‖valF (gPt p ≫ b) _ (t i).val‖ ≤ δ ∧ (b (cPt p) ∈ Om → ‖valF (gPt p ≫ b) _ (t i).val‖ = δ) := by
  have := C.isIntegral_G
  have := C.isOpenImmersion_a
  have := C.nonempty_A
  have hA := C.isPullback_a
  haveI : IsIntegral C.A.left := isIntegral_of_isOpenImmersion C.a
  obtain ⟨ξ, hξ⟩ := exists_generic C.A.left
  obtain ⟨j, hj⟩ := exists_basicOpen_theta T
  have lθ : C.A.left.basicOpen (T.θ.f j) ≤ T.L.L.U j := C.A.left.basicOpen_le _
  obtain ⟨θ₀, hθ₀⟩ : IsUnit (resG _ lθ (T.θ.f j)) := C.A.left.toRingedSpace.isUnit_res_basicOpen (T.θ.f j)
  let V : M.ι → C.A.left.Opens := fun i => C.A.left.basicOpen (T.θ.f j) ⊓ C.a ⁻¹ᵁ M.U i ⊓ D i
  have l₁ : ∀ i, V i ≤ C.A.left.basicOpen (T.θ.f j) := fun i => inf_le_left.trans inf_le_left
  have l₂ : ∀ i, V i ≤ (LB.div T.L.L (M.pull C.a)).U (j, fun _ => i) := fun i x hx =>
    ⟨lθ hx.1.1, mem_pull.2 hx.1.2⟩
  choose t ht using fun i => exists_push C.a (V i)
    (Semi.res (l₁ i) θ₀ * (Semi.res (l₂ i) (w.s (j, fun _ => i)))⁻¹)
  have ht' : ∀ i (Y : Scheme.{0}) (r : Y ⟶ C.A.left) (y : Y), r y ∈ V i →
      gm (r ≫ C.a) y _ (t i) = gm r y _ θ₀ * (gm r y _ (w.s (j, fun _ => i)))⁻¹ := fun i Y r y hy => by
    rw [ht i Y r y hy, map_mul, map_inv, gm_res r y _ hy, gm_res r y _ hy]
  have hE : ∀ i, C.a ''ᵁ V i ≤ M.U i := fun i => image_le C.a (inf_le_left.trans inf_le_right)
  have back : ∀ i (x : C.A.left), C.a x ∈ C.a ''ᵁ V i → x ∈ V i := fun i x hx =>
    (C.a.preimage_image_eq (V i)).le hx
  refine ⟨fun i => C.a ''ᵁ V i, t, hE, fun i hi => ⟨C.a ξ, ξ, ⟨⟨hξ _ hj, hξ _ (preimage_nonempty C.a ξ hi)⟩,
    hξ _ (hD i)⟩, rfl⟩, fun i k => ?_, fun p _ y => ?_⟩
  · have l : C.a ''ᵁ V i ⊓ C.a ''ᵁ V k ≤ M.U i ⊓ M.U k := inf_le_inf (hE i) (hE k)
    have e : Semi.res inf_le_left (t i) = Semi.res l (M.g i k) * Semi.res inf_le_right (t k) := by
      refine unit_eq_of_gm C.a ξ hξ fun hm => ?_
      rw [map_mul, gm_res _ ξ _ hm, gm_res _ ξ _ hm, gm_res _ ξ _ hm]
      have m₁ := back i ξ hm.1
      have m₂ := back k ξ hm.2
      have e₁ := ht' i _ (𝟙 _) ξ m₁
      have e₂ := ht' k _ (𝟙 _) ξ m₂
      have e₃ := gm_isGen hw (𝟙 _) ξ j j (fun _ => i) (fun _ => k) (l₂ i m₁).1 (l₂ i m₁).1 (l₂ i m₁).2 (l₂ k m₂).2
      have e₄ := gm_pull_g M C.a (𝟙 _) ξ (fun _ => i) (fun _ => k) (l₂ i m₁).2 (l₂ k m₂).2
      rw [gm_self T.L.isLB (𝟙 _) ξ (l₂ i m₁).1, e₄, _root_.one_mul] at e₃
      unfold gv at e₃
      rw [Category.id_comp] at e₁ e₂ e₃
      rw [e₁, e₂, e₃, mul_inv, inv_inv, mul_left_comm]
    intro Y r y a₁ a₂
    have hm : r y ∈ C.a ''ᵁ V i ⊓ C.a ''ᵁ V k := ⟨a₁, a₂⟩
    have := congrArg (gm r y _) e
    rwa [map_mul, gm_res _ y _ hm, gm_res _ y _ hm, gm_res _ y _ hm] at this
  · have lift : ∀ (b : Sp (OO p) ⟶ C.G.toScheme) (i : M.ι), Set.range (gPt p ≫ b) ⊆ (C.a ''ᵁ V i : C.G.toScheme.Opens) →
        ∃ x : Sp (PadicAlgCl p) ⟶ C.A.left, x ≫ C.a = gPt p ≫ b := fun b i hr =>
      ⟨IsOpenImmersion.lift C.a (gPt p ≫ b) (fun s hs => by
        obtain ⟨s', -, rfl⟩ := hr hs
        exact ⟨s', rfl⟩), IsOpenImmersion.lift_fac _ _ _⟩
    by_cases hy : ∃ y' : Sp (PadicAlgCl p) ⟶ C.U.toScheme, y' ≫ C.U.ι = y
    · obtain ⟨y', rfl⟩ := hy
      obtain ⟨δ, hδ, H⟩ := hν.theta p y'
      refine ⟨δ, hδ, fun b i hb hc hr => ?_⟩
      obtain ⟨x, hx⟩ := lift b i hr
      let z : Sp (PadicAlgCl p) := IsLocalRing.closedPoint _
      have hz' : (x ≫ C.a) z ∈ C.a ''ᵁ V i := hx ▸ mem_of_range hr z
      have hz : x z ∈ V i := back i _ hz'
      have hxy : x ≫ C.A.hom = y' := by
        rw [← cancel_mono C.U.ι, Category.assoc, ← hA.w, reassoc_of% hx, ← hb, Category.assoc]
      obtain ⟨H₁, H₂⟩ := H x j hxy (range_sub z (l₂ i hz).1) ⟨b, hx.symm, trivial⟩
      have H₃ := hn p x i j ⟨b, hx.symm, hc⟩ (range_sub z (l₂ i hz).1) (range_sub z hz.2)
      have e₁ : valF (x ≫ C.a) _ (t i).val * valF x _ (w.s (j, fun _ => i)).val = valF x _ θ₀.val := by
        apply (toStk z).injective
        rw [map_mul, toStk_valF _ _ z hz', toStk_valF x _ z (l₂ i hz), toStk_valF x _ z (l₁ i hz), ht' i _ x z hz,
          ← Units.val_mul, inv_mul_cancel_right]
      have e₂ : valF x _ θ₀.val = valF x _ (T.θ.f j) := by
        rw [hθ₀, valF, valF, dif_pos ((top_le_iff_mem x _ z).2 (l₁ i hz)),
          dif_pos ((top_le_iff_mem x _ z).2 (lθ (l₁ i hz)))]
        congr 1
        change (C.A.left.presheaf.map (homOfLE lθ).op ≫ x.appLE _ _ _).hom _ = _
        rw [Scheme.Hom.map_appLE]
      have e₃ : ‖valF (gPt p ≫ b) _ (t i).val‖ = ‖valF x _ (T.θ.f j)‖ * ν p x j := by
        rw [← e₂, ← e₁, norm_mul, _root_.mul_assoc, H₃, _root_.mul_one, hx]
      rw [e₃]
      exact ⟨H₁, fun ho => H₂.2 ⟨b, hx.symm, ho⟩⟩
    · refine ⟨1, one_pos, fun b i hb _ hr => (hy ?_).elim⟩
      obtain ⟨x, hx⟩ := lift b i hr
      exact ⟨x ≫ C.A.hom, by rw [Category.assoc, ← hA.w, reassoc_of% hx, ← hb, Category.assoc]⟩
end GlobalTheory.ThetaLocal
