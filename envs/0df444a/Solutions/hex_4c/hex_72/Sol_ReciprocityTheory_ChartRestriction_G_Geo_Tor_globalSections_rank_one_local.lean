-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.globalSections_rank_one_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:25:51.460272+00:00
-- url     : https://prove2.me/submissions/33dfeb21-7a1f-419a-b546-a44cf49c541b

import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_94.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_of_id
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hT : SecTwistSt) {K : Type} [CommRing K] [IsLocalRing K] (P : PolAV (Sp K)) :
    ∃ b : LB.Sec P.L, ∀ s : LB.Sec P.L, ∃! a : K, ∀ i, s.f i = constFn P.A.hom _ a * b.f i := by
  obtain ⟨⟨b, hb⟩, -⟩ := hT _ P 1 le_rfl K (𝟙 _) 1
  let T : Over (Sp K) := Over.mk (𝟙 _)
  have := P.isAb.comm
  have e : translPt P.A (1 : T ⟶ P.A) = snd T P.A := by
    show (fst T P.A ≫ 1) * snd T P.A = _
    rw [MonObj.comp_one, _root_.one_mul]
  let ρ : P.A ⟶ T ⊗ P.A := lift (Over.homMk P.A.hom (Category.comp_id _)) (𝟙 _)
  have ρ₂ : ρ.left ≫ (snd T P.A).left = 𝟙 _ := congrArg (fun q => q.left) (lift_snd _ _ : ρ ≫ _ = _)
  have ρ₁ : ρ.left ≫ (fst T P.A).left = P.A.hom := congrArg (fun q => q.left) (lift_fst _ _ : ρ ≫ _ = _)
  have sq : (snd T P.A).left ≫ P.A.hom = (fst T P.A).left := pullback.condition.symm.trans (Category.comp_id _)
  have ρ₃ : (snd T P.A).left ≫ ρ.left = 𝟙 _ := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ρ₁).trans (sq.trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ρ₂).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  have i₀ : Fin (1 ^ P.g) := ⟨0, by simp⟩
  have one : ∀ a : Fin (1 ^ P.g), a = i₀ := fun a => Fin.ext (by have := a.2; have := i₀.2; simp at *; omega)
  have su : ∀ {M : Type} [AddCommMonoid M] (q : Fin (1 ^ P.g) → M), ∑ i, q i = q i₀ := fun q =>
    Finset.sum_eq_single i₀ (fun a _ h => absurd (one a) h) (by simp)
  let φ : Fin 2 → ((T ⊗ P.A).left ⟶ P.A.left) := ![(snd T P.A).left, (translPt P.A (1 : T ⟶ P.A)).left]
  let ε : Fin 2 → ℤ := ![((1 : ℕ) : ℤ) - 1, 1]
  obtain ⟨β, hβ⟩ := exists_sec P.isLB (φ' := fun _ : Fin 1 => 𝟙 P.A.left) (ε' := fun _ => ((1 : ℕ) : ℤ)) (fun U _ h => by
    rw [Fin.prod_univ_two, Fin.prod_univ_one]
    show h _ ^ (((1 : ℕ) : ℤ) - 1) * h (ρ.left ≫ (translPt P.A (1 : T ⟶ P.A)).left) ^ (1 : ℤ) = _
    rw [e, ρ₂]; simp) (pullSec P.L φ ε (b i₀) ρ.left)
  refine ⟨secOfH0 β, fun s => ?_⟩
  obtain ⟨t, ht⟩ := exists_sec P.isLB (φ' := φ) (ε' := ε) (fun U _ h => by simp [φ, ε, e])
    (pullSec P.L (fun _ : Fin 1 => 𝟙 P.A.left) (fun _ => ((1 : ℕ) : ℤ)) (toH0 s) (snd T P.A).left)
  have sp : ∀ {X Y Y' Z : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
      (s : LB.Sec (LB.LinComb L φ ε)) (h : Y' ⟶ Y) (r : Z ⟶ Y') z J, Good L z J →
      sval (pullSec L φ ε s h) r z J = sval s (r ≫ h) z J := fun {X Y Y' Z L K _ φ ε} s h r z J hJ => by
    have m := hJ.mem (fun k => h ≫ φ k) r
    exact ((gs_res r z (wchart_comp_le L φ h _) m _).trans (gs_pull r h z _ (wchart_comp_le L φ h _ m) _)).trans
      (sval_of s (r ≫ h) z J _ fun k => by rw [Category.assoc]).symm
  have key : ∀ a : K, (∀ i, s.f i = constFn P.A.hom _ a * (secOfH0 β).f i) ↔
      ∀ k, t.f k = constFn (fst T P.A).left _ a * (b i₀).f k := fun a => by
    refine (sec_eq_iff _ _ _ _).trans (Iff.trans ⟨fun h k z hz => ?_, fun h i y hy => ?_⟩
      (sec_eq_iff (L := LB.LinComb P.L φ ε) (fst T P.A).left t (b i₀) a).symm)
    · choose J hJ using fun χ : (T ⊗ P.A).left ⟶ P.A.left => exists_chart P.isLB (χ z)
      have m := hJ ((𝟙 _ ≫ (snd T P.A).left) ≫ 𝟙 _)
      have k₁ := gs_of_id (𝟙 _ ≫ (snd T P.A).left) z (by simpa using m) (h _ _ (by simpa using m))
      have a₁ : sval t (𝟙 _) z J = _ := ((ht _ _ z J hJ).trans (sp _ _ _ z J hJ)).trans
        (gs_res _ z (h0_le fun _ => J ((𝟙 _ ≫ (snd T P.A).left) ≫ 𝟙 _)) (Good.mem hJ (fun _ : Fin 1 => 𝟙 _) _) _)
      have a₂ := (gs_res (𝟙 _ ≫ (snd T P.A).left) z (chart_le_weighted_chart_single (J ((𝟙 _ ≫ (snd T P.A).left) ≫ 𝟙 _))) (by simpa using m) _).trans
        ((hβ _ _ z J hJ).trans (sp _ _ _ z J hJ))
      replace a₂ := a₂.trans (congrArg (sval (L := P.L) (φ := φ) (ε := ε) (b i₀) · z J)
        (show (𝟙 _ ≫ (snd T P.A).left) ≫ ρ.left = 𝟙 _ by rw [Category.assoc, ρ₃, Category.comp_id]))
      replace k₁ := k₁.trans (congrArg (fun q => cst q z a * _)
        (show (𝟙 _ ≫ (snd T P.A).left) ≫ P.A.hom = (fst T P.A).left by rw [Category.id_comp, sq]))
      exact (sec_trans (φ := φ) (ε := ε) t (𝟙 _) z hz (Good.mem hJ φ _)).trans (((congrArg _ (a₁.trans (k₁.trans
        (congrArg _ a₂)))).trans (mul_left_comm _ _ _)).trans (congrArg _
        (sec_trans (φ := φ) (ε := ε) (b i₀) (𝟙 _) z hz (Good.mem hJ φ _)).symm))
    · obtain ⟨J, hJ, hj⟩ := exists_good _ P.isLB y (fun _ : Fin 1 => 𝟙 _ ≫ 𝟙 _) (fun _ => i) (fun _ _ _ => rfl) fun _ => hy
      have m := hJ.mem φ ρ.left
      have k₁ := gs_of_id ρ.left y m (h _ _ m)
      have a₁ : sval t ρ.left y J = _ := (ht _ _ y J hJ).trans (sp _ _ _ y J hJ)
      have a₂ := (hβ _ (𝟙 _) y J hJ).trans (sp _ _ _ y J hJ)
      rw [ρ₂, sval_of _ _ y J (fun _ => i) hj] at a₁
      rw [Category.id_comp, sval_of _ _ y J (fun _ => i) hj] at a₂
      rw [ρ₁] at k₁
      exact (gs_res (𝟙 _) y (h0_le fun _ => i) (chart_le_weighted_chart_single i hy) _).symm.trans (a₁.symm.trans (k₁.trans (congrArg _
        (a₂.symm.trans (gs_res (𝟙 _) y (chart_le_weighted_chart_single i) hy _).symm))))
  simp only [key]
  obtain ⟨r, hr, hu⟩ := hb t
  let eq' := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  refine ⟨eq' (r i₀), fun k => (hr k).trans ((su _).trans (congrArg (· * _) ?_)), fun a ha => ?_⟩
  · exact congrArg (fun q => ((fst T P.A).left.appLE ⊤ _ (fun _ _ => trivial)).hom q) (eq'.symm_apply_apply _).symm
  · rw [← hu (fun _ => eq'.symm a) fun k => (ha k).trans (Eq.symm ((su _).trans rfl)), RingEquiv.apply_symm_apply]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
