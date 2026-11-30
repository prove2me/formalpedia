-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gen_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:46:16.006165+00:00
-- url     : https://prove2.me/submissions/6598b3c8-57e2-45e0-8400-ebeb42609982

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Theorems.hex_a1.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_extend
import Theorems.hex_3d.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec_ne_obj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one
import Theorems.hex_72.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_stalkMap
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Out_proved_CubePullSt
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {B : Type} [CommRing B]
  {b : Base l B} {X : Scheme.{0}} {s : X ⟶ Sp B}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hS : SecBaseChangeAnySt) (o : Obj D l b s) {S K : Type} [CommRing S] [Field K] {x : Sp S ⟶ X}
    {t : SAB H (Sp S)} (m₀ : SABMap t o.t x) (θ : LB.Sec t.PP.L)
    (hθ : ∀ σ : LB.Sec t.PP.L, ∃ a : S, ∀ i, σ.f i = constFn t.G.hom _ a * θ.f i) (ψ : S →+* K) {t' : SAB H (Sp K)}
    (m : SABMap t' t (spMap ψ)) : ¬ ∀ y j, m.φ y ∈ t.PP.L.U j → gs m.φ y _ (θ.f j) = 0 := by
  intro h0
  have hp : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  let R := Localization.AtPrime (RingHom.ker ψ)
  have hu : ∀ y : (RingHom.ker ψ).primeCompl, IsUnit (ψ y) := fun y => (Ne.isUnit y.2)
  let g : R →+* K := IsLocalization.lift hu
  have hg : spMap ψ = spMap g ≫ spMap (algebraMap S R) := by rw [← spMap_comp, IsLocalization.lift_comp]
  obtain ⟨PP', cub, sym, adj, prim, m₁, -⟩ := sabPull proved_CubePullSt (spMap (algebraMap S R)) t
  obtain ⟨n, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m₀ m₁
  have H₂ : IsPullback (m₁.cart.1.lift m.φ (t'.G.hom ≫ spMap g) (by rw [m.cart.1.w, hg, Category.assoc])) t'.G.hom _
      (spMap g) := IsPullback.of_right (by rw [m₁.cart.1.lift_fst, ← hg]; exact m.cart.1) (m₁.cart.1.lift_snd _ _ _) m₁.cart.1
  obtain ⟨β, hβ⟩ := exists_sec_ne_obj hS o n g H₂
  obtain ⟨w₁, g₁, -⟩ := m₁.lin
  have : IsProper t.G.hom := MorphismProperty.of_isPullback (P := @IsProper) m₀.cart.1 o.proper
  have : CompactSpace t.G.left := QuasiCompact.compactSpace_of_compactSpace t.G.hom
  obtain ⟨a, ha, σ, hσ⟩ := exists_extend (RingHom.ker ψ).primeCompl m₁.cart.1 t.PP.isLB PP'.isLB ((isGen_iff w₁).1 g₁) β
  obtain ⟨c, hc⟩ := hθ σ
  refine hβ fun y k hk => ?_
  have k₁ := m₁.cart.1.lift_fst m.φ (t'.G.hom ≫ spMap g) (by rw [m.cart.1.w, hg, Category.assoc])
  generalize m₁.cart.1.lift m.φ (t'.G.hom ≫ spMap g) _ = r at hk k₁ ⊢
  obtain ⟨j, hj⟩ := exists_chart t.PP.isLB (m₁.φ (r y))
  have hj' : m.φ y ∈ t.PP.L.U j := (congrArg (fun q => q y ∈ t.PP.L.U j) k₁).mp hj
  have e := congrArg (r.stalkMap y).hom (hσ (r y) j k hj hk)
  have e₁ : (r.stalkMap y).hom (gs m₁.φ (r y) _ (σ.f j)) = 0 := by
    have e₂ := (gs_pull (𝟙 _) m₁.φ (r y) _ hj (σ.f j)).trans (congrArg (fun q => gs q _ _ (σ.f j)) (Category.id_comp _))
    rw [← e₂, ← gs_stalkMap r y _ hj, gs_pull r m₁.φ y _ hj, k₁, hc, gs_mul _ y _ hj', h0 y j hj', mul_zero]
  rw [e₁, map_mul, map_mul, cst_stalkMap, ← gs_stalkMap r y _ hk, ← Category.assoc, k₁, m.cart.1.w, cst_comp] at e
  have u₁ : IsUnit (cst t'.G.hom y (ψ a)) := IsUnit.of_mul_eq_one (cst t'.G.hom y (ψ a)⁻¹) (by
    rw [← cst_mul, mul_inv_cancel₀ ha, cst_one])
  exact ((Units.isUnit _).map _).mul_right_eq_zero.1 (u₁.mul_right_eq_zero.1 e.symm)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
