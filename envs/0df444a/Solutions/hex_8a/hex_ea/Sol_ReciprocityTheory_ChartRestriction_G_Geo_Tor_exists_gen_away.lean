-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_gen_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:50:57.493757+00:00
-- url     : https://prove2.me/submissions/16546182-3e25-4675-b81f-31d90e3b4293

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Theorems.hex_53.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isReduced_of_smooth
import Theorems.hex_6c.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_ne
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a1.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_extend
import Theorems.hex_a8.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sab
import Theorems.hex_3d.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec_ne_obj
import Theorems.hex_f2.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_comp
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {B : Type} [CommRing B]
  {b : Base l B} {X : Scheme.{0}} {s : X ⟶ Sp B}
set_option maxHeartbeats 1000000
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hS : SecBaseChangeAnySt) (hT : SecTwistSt) (o : Obj D l b s) {K : Type} [CommRing K] {x : Sp K ⟶ X}
    {t : SAB H (Sp K)} (n : SABMap t o.t x) (p : Ideal K) [p.IsPrime] : ∃ g ∉ p, ∀ (t' : SAB H (Sp (Localization.Away g)))
      (_ : SABMap t' t (spMap (algebraMap K _))), ∃ β : LB.Sec t'.PP.L, ∀ σ : LB.Sec t'.PP.L,
        ∃! a : Localization.Away g, ∀ i, σ.f i = constFn t'.G.hom _ a * β.f i := by
  have : IsProper t.G.hom := MorphismProperty.of_isPullback (P := @IsProper) n.cart.1 o.proper
  have : CompactSpace t.G.left := QuasiCompact.compactSpace_of_compactSpace t.G.hom
  have := t.semi.smooth
  obtain ⟨t₁, ⟨m₁⟩⟩ := exists_sab (spMap (algebraMap K (Localization.AtPrime p))) t
  obtain ⟨n₁, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ n m₁
  obtain ⟨t₂, ⟨m₂⟩⟩ := exists_sab (spMap (IsLocalRing.residue (Localization.AtPrime p))) t₁
  obtain ⟨β, hβ⟩ := exists_sec_ne_obj hS o n₁ _ m₂.cart.1
  obtain ⟨w₁, g₁, -⟩ := m₁.lin
  obtain ⟨a, ha, σ, hσ⟩ := exists_extend p.primeCompl m₁.cart.1 t.PP.isLB t₁.PP.isLB ((isGen_iff w₁).1 g₁) β
  have := t₂.semi.smooth
  have : IsReduced t₂.G.left := isReduced_of_smooth t₂.G.hom
  obtain ⟨y, j, hj, hu⟩ : ∃ y j, ∃ _ : m₁.φ (m₂.φ y) ∈ t.PP.L.U j, m₁.φ (m₂.φ y) ∈ t.G.left.basicOpen (σ.f j) := by
    by_contra hc
    push Not at hc
    refine hβ fun y k hk => ?_
    obtain ⟨j, hj⟩ := exists_chart t.PP.isLB (m₁.φ (m₂.φ y))
    have z : ((m₂.φ ≫ m₁.φ).app _).hom (σ.f j) = 0 := eq_zero_of_basicOpen_eq_bot _ (by
      rw [← Scheme.preimage_basicOpen, eq_bot_iff]
      exact fun y' hy' => hc y' j (t.G.left.basicOpen_le _ hy') hy')
    have e := congrArg (m₂.φ.stalkMap y).hom (hσ (m₂.φ y) j k hj hk)
    rw [← gs_comp m₂.φ _ y _ hj, ← Category.id_comp (m₂.φ ≫ m₁.φ), ← gs_pull (𝟙 _) _ y _ hj, z, gs_zero _ y _ hj, map_mul, map_mul,
      ← gs_stalkMap m₂.φ y _ hk, m₁.cart.1.w, cst_comp] at e
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.AtPrime p) (⟨a, ha⟩ : p.primeCompl)
    have u₁ : IsUnit (cst t₁.G.hom (m₂.φ y) (algebraMap K _ a)) := IsUnit.of_mul_eq_one (cst t₁.G.hom _ (↑u⁻¹)) (by
      rw [← cst_mul, ← show (u : Localization.AtPrime p) = algebraMap K _ a from hu, Units.mul_inv, cst_one])
    exact ((Units.isUnit _).map _).mul_right_eq_zero.1 ((u₁.map _).mul_right_eq_zero.1 e.symm)
  have hp : t.G.hom (m₁.φ (m₂.φ y)) = (⟨p, ‹_›⟩ : PrimeSpectrum K) := by
    have e : (m₂.φ ≫ m₁.φ) ≫ t.G.hom = t₂.G.hom ≫ spMap (IsLocalRing.residue _) ≫ spMap (algebraMap K _) := by
      rw [Category.assoc, m₁.cart.1.w, ← Category.assoc, m₂.cart.1.w, Category.assoc]
    refine (congrArg (fun q => q y) e).trans (PrimeSpectrum.ext ?_)
    show ((t₂.G.hom y).asIdeal.comap (IsLocalRing.residue _)).comap (algebraMap K _) = p
    have := (t₂.G.hom y).isPrime
    rw [Ideal.eq_bot_of_prime (t₂.G.hom y).asIdeal, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
    exact Localization.AtPrime.under_maximalIdeal
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hg, hW⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
    (⟨_, hu, hp⟩ : (⟨p, ‹_›⟩ : PrimeSpectrum K) ∈ t.G.hom '' (t.G.left.basicOpen (σ.f j) : Set _))
    (t.G.hom.isOpenMap _ (t.G.left.basicOpen (σ.f j)).2)
  refine ⟨g, hg, fun t' m => ?_⟩
  obtain ⟨n', -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ n m
  obtain ⟨w, gw', -⟩ := m.lin
  obtain ⟨σ', hσ'⟩ := sec_pull_down ((isGen_iff w).1 gw') t.PP.isLB t'.PP.isLB σ
  refine ⟨σ', gen_of_ne hT o n' σ' fun k _ χ t₃ m₃ h0 => ?_⟩
  let z : Sp k := IsLocalRing.closedPoint k
  obtain ⟨y', hy', e'⟩ := hW (show (spMap χ ≫ spMap (algebraMap K (Localization.Away g))) z ∈ PrimeSpectrum.basicOpen g from
    fun h => (show χ (algebraMap K _ g) ∈ IsLocalRing.maximalIdeal k from h) ((IsLocalization.Away.algebraMap_isUnit g).map χ))
  obtain ⟨y₃, e₃, -⟩ := Scheme.exists_preimage_of_isPullback (m₃.cart.1.paste_horiz m.cart.1) y' z e'
  have hj' : (m₃.φ ≫ m.φ) y₃ ∈ t.PP.L.U j := e₃ ▸ t.G.left.basicOpen_le _ hy'
  obtain ⟨i, hi⟩ := exists_chart t'.PP.isLB (m₃.φ y₃)
  have v := hσ' _ m₃.φ y₃ j i hj' hi
  rw [h0 y₃ i hi, mul_zero, gs_eq _ y₃ _ hj'] at v
  have := ((Scheme.mem_basicOpen _ _ _ hj').1 (e₃ ▸ hy')).map ((m₃.φ ≫ m.φ).stalkMap y₃).hom
  exact not_isUnit_zero (v ▸ (Scheme.Hom.germ_stalkMap_apply (m₃.φ ≫ m.φ) _ y₃ hj' (σ.f j)) ▸ this)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
