-- Prove2me | solution 1 for GlobalTheory.FrameFinite.exists_gen_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:53:30.4827+00:00
-- url     : https://prove2.me/submissions/60e4bb6e-b66e-423d-a245-0dd9e6a0449a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
import Theorems.hex_c5.hex_89.Thm_GlobalTheory_FrameFinite_exists_gen_of_affine
import Theorems.hex_50.hex_c9.Thm_GlobalTheory_FrameFinite_exists_det
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_75.hex_6f.Thm_GlobalTheory_FrameFinite_exists_frames
import Theorems.hex_f1.hex_da.Thm_GlobalTheory_FrameFinite_exists_det_trans
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis
variable {Z Y C : Scheme.{0}} {f : Z ⟶ Y} {G : Over Z} {G' : Over Y} {g : G.left ⟶ G'.left}
  [GrpObj G] [GrpObj G'] {L : LB G.left} {L' : LB G'.left} {w : LB.Iso L (L'.pull g)} {N : ℕ}
namespace GlobalTheory.FrameFinite
theorem _root_.solution (hg : IsPullback g G.hom G'.hom f) (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB)
    (A : AmpFrames G L N) (s₁ : ∀ i, StableBas fun _ : Fin 1 => SecM.ofSec G (A.th i))
    (s₂ : ∀ i, StableBas fun k => SecM.ofSec G (A.b i k)) (q : C ⟶ Z) (i₀ : A.A.ι) (q₀ : C ⟶ (A.A.U i₀).toScheme)
    (hq : q₀ ≫ (A.A.U i₀).ι ≫ f = q ≫ f) : ∃ t : (A.A.pull q).Gen, t.IsGen := by
  obtain ⟨th, t₁, d₁⟩ := exists_frames hg hw hL' hL _ s₁
  obtain ⟨b, t₂, d₂⟩ := exists_frames hg hw hL' hL _ s₂
  let ρ : ∀ {T : Scheme.{0}} (r : T ⟶ C), Over.mk (r ≫ q ≫ f) ⟶ (Over.map f).obj (Over.mk (A.A.U i₀).ι) :=
    fun r => Over.homMk (r ≫ q₀) ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) hq))
  let χ : ∀ {T : Scheme.{0}} (r : T ⟶ C) {i} (x : T ⟶ (A.A.U i).toScheme), x ≫ (A.A.U i).ι = r ≫ q →
      (Over.mk (r ≫ q ≫ f) ⟶ (Over.map f).obj (Over.mk (A.A.U i).ι)) :=
    fun r _ x hx => Over.homMk x ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f) hx).trans (Category.assoc _ _ _)))
  refine exists_gen_of_affine A.isLB q
    (fun T r i d => ∃ (x : T ⟶ (A.A.U i).toScheme) (hx : x ≫ (A.A.U i).ι = r ≫ q) (c m : Γ(T, ⊤)ˣ),
      Det (th i) (th i₀) (χ r x hx) (ρ r) c.val ∧ Det (b i) (b i₀) (χ r x hx) (ρ r) m.val ∧
        d = (c ^ A.r * m ^ A.s).val) (fun T _ r i hi => ?_) ?_ ?_
  · have hr : Set.range (r ≫ q) ⊆ Set.range (A.A.U i).ι := by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨_, hi y⟩, rfl⟩
    have : IsAffine (Over.mk (r ≫ q ≫ f)).left := ‹IsAffine T›
    have hx := IsOpenImmersion.lift_fac _ _ hr
    obtain ⟨c, hc⟩ := exists_det (t₁ i) (t₁ i₀) (χ r _ hx) (ρ r)
    obtain ⟨m, hm⟩ := exists_det (t₂ i) (t₂ i₀) (χ r _ hx) (ρ r)
    exact ⟨_, Units.isUnit _, _, hx, c, m, hc, hm, rfl⟩
  · rintro T T' s r i _ ⟨x, hx, c, m, hc, hm, rfl⟩
    let s' : Over.mk ((s ≫ r) ≫ q ≫ f) ⟶ Over.mk (r ≫ q ≫ f) := Over.homMk s (Category.assoc _ _ _).symm
    let φ : Γ(T, ⊤)ˣ →* Γ(T', ⊤)ˣ := Units.map (pa s (V := ⊤) (le_pre_top _)).toMonoidHom
    have hx' : (s ≫ x) ≫ (A.A.U i).ι = (s ≫ r) ≫ q := by rw [Category.assoc, hx, Category.assoc]
    have e₁ : s' ≫ χ r x hx = χ (s ≫ r) (s ≫ x) hx' := Over.OverMorphism.ext rfl
    have e₂ : s' ≫ ρ r = ρ (s ≫ r) := Over.OverMorphism.ext (Category.assoc _ _ _).symm
    refine ⟨s ≫ x, hx', φ c, φ m, hc.comp s' e₁ e₂, hm.comp s' e₁ e₂, ?_⟩
    rw [← map_zpow, ← map_zpow, ← map_mul]
    rfl
  · rintro T _ r i j _ _ h ⟨x, hx, c, m, hc, hm, rfl⟩ ⟨x', hx', c', m', hc', hm', rfl⟩
    have hr : Set.range (r ≫ q) ⊆ Set.range (A.A.U i ⊓ A.A.U j).ι := by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨_, h (show y ∈ (⊤ : T.Opens) from trivial)⟩, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : T ⟶ (A.A.U i ⊓ A.A.U j).toScheme, s ≫ (A.A.U i ⊓ A.A.U j).ι = r ≫ q :=
      ⟨_, IsOpenImmersion.lift_fac _ _ hr⟩
    have : IsAffine (Over.mk (r ≫ q ≫ f)).left := ‹IsAffine T›
    obtain ⟨c₀, m₀, k₁, k₂, k₃⟩ := exists_det_trans hL A i j
    let s' : Over.mk (r ≫ q ≫ f) ⟶ (Over.map f).obj (Over.mk (A.A.U i ⊓ A.A.U j).ι) :=
      Over.homMk s ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hs).trans (Category.assoc _ _ _)))
    let φ : Γ((A.A.U i ⊓ A.A.U j).toScheme, ⊤)ˣ →* Γ(T, ⊤)ˣ :=
      Units.map (pa s (V := ⊤) (le_pre_top _)).toMonoidHom
    have e₁ : s ≫ Z.homOfLE inf_le_left = x := by
      rw [← cancel_mono (A.A.U i).ι, Category.assoc, Scheme.homOfLE_ι, hs, hx]
    have e₂ : s ≫ Z.homOfLE inf_le_right = x' := by
      rw [← cancel_mono (A.A.U j).ι, Category.assoc, Scheme.homOfLE_ι, hs, hx']
    have a₁ : c = φ c₀ * c' := Units.ext (hc.mul (t₁ i₀) hc' ((d₁ _ _ _ _ _ _ k₁).comp s'
      (Over.OverMorphism.ext e₁) (Over.OverMorphism.ext e₂)))
    have a₂ : m = φ m₀ * m' := Units.ext (hm.mul (t₂ i₀) hm' ((d₂ _ _ _ _ _ _ k₂).comp s'
      (Over.OverMorphism.ext e₁) (Over.OverMorphism.ext e₂)))
    rw [← pa_pa _ s (top_le le_rfl) (le_pre_top _) _ hs h, k₃, a₁, a₂, mul_zpow, mul_zpow, _root_.mul_mul_mul_comm,
      ← map_zpow, ← map_zpow, ← map_mul]
    rfl
end GlobalTheory.FrameFinite
