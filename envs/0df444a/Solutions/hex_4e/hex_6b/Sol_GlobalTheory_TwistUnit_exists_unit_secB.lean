-- Prove2me | solution 1 for GlobalTheory.TwistUnit.exists_unit_secB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:41:29.437073+00:00
-- url     : https://prove2.me/submissions/7efce7dc-54f6-48de-be33-29932fe5633a

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_e7.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LiftOUnique
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Theorems.hex_40.hex_06.Thm_GlobalTheory_TwistUnit_unitAt_iter
import Theorems.hex_ca.hex_f6.Thm_GlobalTheory_TwistUnit_unitAt_pow
import Theorems.hex_94.hex_b3.Thm_GlobalTheory_TwistUnit_unitAt_gen
import Theorems.hex_d4.hex_36.Thm_GlobalTheory_TwistUnit_isUnit_sval_of
import Theorems.hex_9a.hex_c8.Thm_GlobalTheory_TwistUnit_exists_div_ext
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0b.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_comp_cQ
import Theorems.hex_af.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_famB
import Theorems.hex_a5.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_lin
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_92.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_unitAt_iter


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.TwistUnit
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits TopologicalSpace
namespace GlobalTheory.TwistUnit
theorem _root_.solution (hLaws : Laws) (hTW : TwistBCSpanStatement) {R : Type} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] (D : DegPre R) (k : ℕ) (hk : 4 ≤ k) (χ : D.X)
    {O : Type} [CommRing O] [IsLocalRing O] (f : R →+* O) [IsLocalHom f]
    (m : Over.mk (Spec.map (CommRingCat.ofHom f)) ⟶ D.P.A) :
    ∃ (σ : D.SecB k χ) (K : Type) (_ : Field K) (g : O →+* K), IsLocalHom g ∧
      ∃ (z : Spec (CommRingCat.of K)) (J : (Spec (CommRingCat.of K) ⟶ D.P.A.left) → D.P.L.ι), Good D.P.L z J ∧
        IsUnit (sval σ (Spec.map (CommRingCat.ofHom g) ≫ m.left) z J) := by
  have hL := D.P.isLB
  obtain ⟨K, _, g₀, b₀, hb₀⟩ := exists_div_ext hLaws.mulN D.P k (by omega)
    (Spec.map (CommRingCat.ofHom ((residue O).comp f))) (SectionScalarValuation.cQ D _ χ)
  let g : O →+* K := g₀.comp (residue O)
  have hg : IsLocalHom g := inferInstance
  have hgf : IsLocalHom (g.comp f) := inferInstance
  let T : Over (Spec (CommRingCat.of R)) := Over.mk (Spec.map (CommRingCat.ofHom (g.comp f)))
  let τ₀ : T ⟶ Over.mk (Spec.map (CommRingCat.ofHom ((residue O).comp f))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom g₀)) (by
      show Spec.map (CommRingCat.ofHom g₀) ≫ Spec.map (CommRingCat.ofHom ((residue O).comp f)) =
        Spec.map (CommRingCat.ofHom (g.comp f))
      rw [← Spec.map_comp]; rfl)
  let τ : T ⟶ Over.mk (Spec.map (CommRingCat.ofHom f)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom g)) (by
      show Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
        Spec.map (CommRingCat.ofHom (g.comp f))
      rw [← Spec.map_comp]; rfl)
  have hb₁ : b₀ ≫ (mulA D.P.A k).left = (SectionScalarValuation.cQ D T χ).left :=
    hb₀.trans (congrArg (fun q => q.left) (SectionScalarValuation.comp_cQ D τ₀ χ))
  have hw : b₀ ≫ D.P.A.hom = T.hom := by
    rw [← Over.w (mulA D.P.A k), ← Category.assoc, hb₁, Over.w]
  let b : T ⟶ D.P.A := Over.homMk b₀ hw
  have hb : b ^ k = SectionScalarValuation.cQ D T χ := by
    have e : b ^ k = b ≫ mulA D.P.A k :=
      (congrArg (· ^ k) (Category.comp_id b).symm).trans (MonObj.comp_pow (𝟙 D.P.A) k b).symm
    rw [e]
    exact Over.OverMorphism.ext hb₁
  let ρ : T ⟶ T ⊗ D.P.A := lift (𝟙 T) (τ ≫ m)
  let z : Spec (CommRingCat.of K) := closedPoint K
  obtain ⟨G, hG⟩ := exists_gen_of_local D.P.L hL (K := Fin 2)
    ![(SectionScalarValuation.cQ D T χ).left, (1 : T ⟶ D.P.A).left] ![-1, 1]
  have u₁ := unitAt_iter (Spec.map (CommRingCat.ofHom (g.comp f))) hLaws.square D.P b (ρ.left z) (k - 2)
  have u₂ := unitAt_pow hLaws.ample D.P k hk (translPt D.P.A b).left (ρ.left z)
  have u₃ := unitAt_gen G hG (fst T D.P.A).left (ρ.left z)
  have hk2 : k - 2 + 2 = k := by omega
  have hk2' : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
  rw [hk2, hb, hk2'] at u₁
  have q₁ : translPt D.P.A (SectionScalarValuation.cQ D T χ) = snd T D.P.A * SectionScalarValuation.cQ D (T ⊗ D.P.A) χ := by
    rw [mul_comm, ← SectionScalarValuation.comp_cQ D (fst T D.P.A)]; rfl
  have q₂ : (fst T D.P.A).left ≫ (SectionScalarValuation.cQ D T χ).left = (SectionScalarValuation.cQ D (T ⊗ D.P.A) χ).left :=
    congrArg (fun q => q.left) (SectionScalarValuation.comp_cQ D (fst T D.P.A) χ)
  have q₃ : (fst T D.P.A).left ≫ (1 : T ⟶ D.P.A).left = (1 : T ⊗ D.P.A ⟶ D.P.A).left :=
    congrArg (fun q : T ⊗ D.P.A ⟶ D.P.A => q.left) (MonObj.comp_one (M := D.P.A) (fst T D.P.A))
  obtain ⟨s', hs'⟩ : UnitAt D.P.L (fun i => (snd T D.P.A).left ≫ DegPre.famφB D χ i) (DegPre.famε k) (ρ.left z) := by
    refine UnitAt.congr hL (fun U _ h => ?_) ((u₁.mul u₂).mul u₃)
    refine Eq.trans ?_ (SectionScalarValuation.prod_famB D (snd T D.P.A) χ k h).symm
    rw [← q₁, ← q₂, ← q₃, Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_one,
      Fin.prod_univ_two]
    show h (translPt D.P.A (SectionScalarValuation.cQ D T χ)).left ^ (1 : ℤ) * h (snd T D.P.A).left ^ ((k : ℤ) - 2 + 1) *
      h (translPt D.P.A b).left ^ (-((k : ℤ) - 2 + 2)) * h (translPt D.P.A b).left ^ (k : ℤ) *
      (h ((fst T D.P.A).left ≫ (SectionScalarValuation.cQ D T χ).left) ^ (-1 : ℤ) *
        h ((fst T D.P.A).left ≫ (1 : T ⟶ D.P.A).left) ^ (1 : ℤ)) = _
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    module
  choose J hJ using fun ψ : Spec (CommRingCat.of K) ⟶ D.P.A.left => exists_chart hL (ψ z)
  have hJ' : Good D.P.L z J := hJ
  have hu := isUnit_sval_of hL s' ρ.left z hs' J hJ'
  obtain ⟨n, r, σ, hσ⟩ := hTW R D k (by omega) χ K (g.comp f) hgf s'
  have e := SectionScalarValuation.sval_lin (fun l => (fst T D.P.A).left.appTop.hom (r l))
      (fun l => DVR.pullSec D.P.L _ _ (σ l) (snd T D.P.A).left) (fun j => hσ j) ρ.left z hJ'
  rw [e] at hu
  obtain ⟨l, -, hl⟩ := IsLocalRing.exists_of_isUnit_sum hu
  refine ⟨σ l, K, inferInstance, g, hg, z, J, hJ', ?_⟩
  have hl' := isUnit_of_mul_isUnit_right hl
  rw [SectionScalarValuation.sval_pullSec _ _ _ _ _ z hJ', ← Over.comp_left, lift_snd] at hl'
  exact hl'
end GlobalTheory.TwistUnit
