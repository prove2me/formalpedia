-- Prove2me | solution 1 for GlobalTheory.PullGerm.series_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:30:16.380081+00:00
-- url     : https://prove2.me/submissions/22a5c7cd-5498-4f35-973d-44dcebca3da0

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Theorems.hex_b2.hex_c2.Thm_GlobalTheory_PullGerm_gs_eq_germ_fnVal
import Theorems.hex_5a.hex_2e.Thm_GlobalTheory_PullGerm_ev_pt_zero
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_7a.hex_86.Thm_GlobalTheory_JetSer_FBOf_eq_of_germ
import Theorems.hex_16.hex_b1.Thm_GlobalTheory_JetSer_FBOf_exists_good_const
import Theorems.hex_28.hex_71.Thm_GlobalTheory_JetSer_FBOf_gm_eq_germ_fnVal
import Theorems.hex_a3.hex_0e.Thm_GlobalTheory_JetSer_FBOf_val_const
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_c4.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PullGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB ev pt)
open GlobalTheory.FieldBaseChange (constVal gs_scal)
open GlobalTheory.JetSer GlobalTheory.JetSer.FBOf ReciprocityTheory.ChartRestriction.G.Chart
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {d : ℕ}
namespace GlobalTheory.PullGerm
theorem _root_.solution (hJet : JetAlgSt) (hRep : RepSt) {x : JetSer.Fam G (Fin d)} (hx : IsUnivChart G d x)
    {L : LB G.left} (hL : L.IsLB) (j : L.ι) {f : G ⟶ G} {α : Pt R 1 d} (hα : IsMapOf x x f α) {N k q : ℕ}
    (mu : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 G.left, f.left] ![(N : ℤ), -1]))
    (σ : H0 L k) (σ' : H0 L q) (t : R)
    (H : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good L z J →
      sval σ' r z J = constVal (r ≫ G.hom) z t * (sval σ (r ≫ f.left) z J * (val mu r z J).val ^ k))
    {M S S' : PS R 1 d} (hM : IsSer1 x _ (mu.s (fun _ => j)).val M) (hS : IsSer1 x _ (σ.f (fun _ => j)) S)
    (hS' : IsSer1 x _ (σ'.f (fun _ => j)) S') :
    S' = MvPowerSeries.C t * (ev (n := 1) ![α] S * M ^ k) := by
  classical
  obtain ⟨j1, -, j3, -⟩ := hJet R (Fin 1 × Fin d)
  obtain ⟨r1, -⟩ := hRep R G d x hx (Fin 1 × Fin d)
  obtain ⟨Y, hY, -⟩ := r1 (pt R (n := 1) d 0) (TB.WickVanishing.gp_pt 0)
  have hA : Rep x α (fun m => Y m ≫ f) := by
    have := hα.2 1 _ _ hY
    rwa [TB.WickVanishing.gt_comp1_pt_right] at this
  refine j3 _ _ fun m => ?_
  obtain ⟨τ, hτ, -⟩ := j1 m
  refine eq_of_germ fun z => ?_
  obtain ⟨J, hJ, hJ'⟩ := exists_good_const L hL j z
  rw [← hτ, ← hτ]
  let Φ := (((Spec (CommRingCat.of (JetR R (Fin 1 × Fin d) m))).presheaf.germ ⊤ z trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (JetR R (Fin 1 × Fin d) m))).inv.hom).comp τ.toRingHom
  have sv : ∀ (n : ℕ) (s : H0 L n) (r : Spec (CommRingCat.of (JetR R (Fin 1 × Fin d) m)) ⟶ G.left) (g : PS R 1 d),
      (⊤ ≤ r ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => j) ∧
        fnVal r _ (s.f (fun _ => j)) = toJet m g) → Φ g = sval s r z J := fun n s r g h => by
    rw [sval_of s r z J (fun _ => j) fun i => hJ' _ (Set.mem_iInter.1 (h.1 (trivial : z ∈ (⊤ : _))) i)]
    refine Eq.trans ?_ (gs_eq_germ_fnVal _ _ h.1 _ z).symm
    exact congrArg _ (congrArg _ ((hτ _).trans h.2.symm))
  have e₁ := sv _ σ' _ _ (hS' 1 _ _ hY m)
  have e₂ := sv _ σ _ _ (hS 1 _ _ hA m)
  have e₃ : Φ (ev (n := 1) ![pt R d 0] M) = (val mu (Y m).left z J).val := by
    obtain ⟨h1, h2⟩ := hM 1 _ _ hY m
    refine Eq.trans ?_ (congrArg Units.val (val_const hJ' mu _ h1)).symm
    refine Eq.trans ?_ (gm_eq_germ_fnVal _ _ h1 _ z).symm
    exact congrArg _ (congrArg _ ((hτ _).trans h2.symm))
  have e₄ : Φ (MvPowerSeries.C t) = constVal ((Y m).left ≫ G.hom) z t := by
    rw [Over.w (Y m), constVal, gs_eq _ z ⊤ trivial]
    have a₁ : τ (MvPowerSeries.C t) = algebraMap R _ t := τ.commutes t
    have a₂ := congrArg (fun q => q.hom t) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap R (JetR R (Fin 1 × Fin d) m))))
    exact congrArg _ ((congrArg _ a₁).trans a₂)
  rw [ev_pt_zero] at e₁ e₃
  show Φ S' = Φ _
  rw [map_mul, map_mul, map_pow, e₁, e₂, e₃, e₄]
  exact H _ _ z J hJ
end GlobalTheory.PullGerm
