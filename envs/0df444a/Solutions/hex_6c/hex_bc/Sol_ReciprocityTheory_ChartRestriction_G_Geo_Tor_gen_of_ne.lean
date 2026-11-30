-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gen_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:58:08.639044+00:00
-- url     : https://prove2.me/submissions/63009339-5166-4089-a974-27832c5f94d8

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Theorems.hex_96.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Chart_eq_of_loc
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a8.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sab
import Theorems.hex_eb.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_globalSections_rank_one_obj
import Theorems.hex_f2.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_comp
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_31.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_loc_ker
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one
import Theorems.hex_72.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_stalkMap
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
set_option maxHeartbeats 2000000
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hT : SecTwistSt) (o : Obj D l b s) {K : Type} [CommRing K] {x : Sp K ⟶ X} {t' : SAB H (Sp K)}
    (n : SABMap t' o.t x) (σ' : LB.Sec t'.PP.L) (hne₀ : ∀ (k : Type) [Field k] (χ : K →+* k) (t₂ : SAB H (Sp k))
      (m₂ : SABMap t₂ t' (spMap χ)), ¬ ∀ y j, m₂.φ y ∈ t'.PP.L.U j → gs m₂.φ y _ (σ'.f j) = 0) (s' : LB.Sec t'.PP.L) :
    ∃! a : K, ∀ i, s'.f i = constFn t'.G.hom _ a * σ'.f i := by
  classical
  have : IsProper t'.G.hom := MorphismProperty.of_isPullback (P := @IsProper) n.cart.1 o.proper
  have : CompactSpace t'.G.left := QuasiCompact.compactSpace_of_compactSpace t'.G.hom
  have loc : ∀ (p : Ideal K) [p.IsPrime], ∃ (t₁ : SAB H (Sp (Localization.AtPrime p)))
      (m₁ : SABMap t₁ t' (spMap (algebraMap K _))), ∀ τ : LB.Sec t'.PP.L, ∃! a : Localization.AtPrime p,
        ∀ y j, m₁.φ y ∈ t'.PP.L.U j → gs m₁.φ y _ (τ.f j) = cst t₁.G.hom y a * gs m₁.φ y _ (σ'.f j) := fun p _ => by
    obtain ⟨t₁, ⟨m₁⟩⟩ := exists_sab (spMap (algebraMap K (Localization.AtPrime p))) t'
    refine ⟨_, m₁, fun τ => ?_⟩
    obtain ⟨n₁, -⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ n m₁
    obtain ⟨β, hβ⟩ := globalSections_rank_one_obj hT o n₁
    obtain ⟨w₁, g₁, -⟩ := m₁.lin
    have dn := fun τ => sec_pull_down ((isGen_iff w₁).1 g₁) t'.PP.isLB t₁.PP.isLB τ
    choose d hd using dn
    have hd' : ∀ τ y j k, m₁.φ y ∈ t'.PP.L.U j → y ∈ t₁.PP.L.U k →
        gs m₁.φ y _ (τ.f j) = (gw w₁ (𝟙 _) y j k).val * gs (𝟙 _) y _ ((d τ).f k) := fun τ y j k h h' =>
      (congrArg (fun q => gs q y _ (τ.f j)) (Category.id_comp _)).symm.trans (hd τ _ (𝟙 _) y j k h h')
    obtain ⟨a₀, ha₀, -⟩ := hβ (d σ')
    have h₀ : IsUnit a₀ := by
      by_contra hne
      obtain ⟨t₂, ⟨m₂⟩⟩ := exists_sab (spMap (IsLocalRing.residue (Localization.AtPrime p))) t₁
      obtain ⟨n₂, e₂⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ m₁ m₂
      have key : ∀ y k, n₂.φ y ∈ t'.PP.L.U k → gs n₂.φ y _ (σ'.f k) = 0 := fun y k hk₀ => by
        obtain ⟨k', hk'⟩ := exists_chart t₁.PP.isLB (m₂.φ y)
        have hk : m₁.φ (m₂.φ y) ∈ t'.PP.L.U k := (congrArg (fun q => q y ∈ t'.PP.L.U k) e₂).mp hk₀
        rw [show n₂.φ = m₂.φ ≫ m₁.φ from e₂, gs_comp m₂.φ _ y _ hk, hd' σ' _ k k' hk hk', (sec_eq_iff _ _ _ _).1 ha₀ k' _ hk',
          map_mul, map_mul, cst_stalkMap, m₂.cart.1.w, cst_comp, (IsLocalRing.residue_eq_zero_iff _).2 hne, cst, map_zero,
          gs_zero _ y ⊤ trivial, zero_mul, mul_zero]
      clear e₂
      revert n₂
      rw [← spMap_comp]
      exact fun n₂ key => hne₀ _ _ _ n₂ key
    obtain ⟨u, rfl⟩ := h₀
    have iff : ∀ a : Localization.AtPrime p, (∀ y j, m₁.φ y ∈ t'.PP.L.U j → gs m₁.φ y _ (τ.f j) = cst _ y a * gs m₁.φ y _ (σ'.f j)) ↔
        ∀ i, (d τ).f i = constFn _ _ (a * u) * β.f i := fun a => by
      rw [sec_eq_iff]
      refine ⟨fun h k y hk => ?_, fun h y j hj => ?_⟩
      · obtain ⟨j, hj⟩ := exists_chart t'.PP.isLB (m₁.φ y)
        have := h y j hj
        rw [hd' τ y j k hj hk, hd' σ' y j k hj hk, mul_left_comm, Units.mul_right_inj, (sec_eq_iff _ _ _ _).1 ha₀ k y hk] at this
        rw [this, cst_mul, _root_.mul_assoc]
      · obtain ⟨k, hk⟩ := exists_chart t₁.PP.isLB y
        rw [hd' τ y j k hj hk, hd' σ' y j k hj hk, h k y hk, (sec_eq_iff _ _ _ _).1 ha₀ k y hk, cst_mul]
        ring
    obtain ⟨a, ha, hu⟩ := hβ (d τ)
    exact ⟨a * ↑u⁻¹, (iff _).2 (by rwa [Units.inv_mul_cancel_right]), fun a' h =>
      (Units.eq_mul_inv_iff_mul_eq u).2 (hu _ ((iff _).1 h))⟩
  have cadd : ∀ {Z : Scheme.{0}} (q : Z ⟶ Sp K) z a c, cst q z (a + c) = cst q z a + cst q z c := fun q z a c => by
    rw [cst, map_add, gs_eq q z ⊤ trivial, map_add, map_add, ← gs_eq q z ⊤ trivial, ← gs_eq q z ⊤ trivial]; rfl
  let I : Ideal K :=
    { carrier := {r | ∃ a, ∀ j, ∀ y ∈ t'.PP.L.U j,
        cst t'.G.hom y r * gs (𝟙 _) y _ (s'.f j) = cst t'.G.hom y a * gs (𝟙 _) y _ (σ'.f j)}
      add_mem' := fun ⟨a, ha⟩ ⟨c, hc⟩ => ⟨a + c, fun j y hy => by rw [cadd, cadd, add_mul, add_mul, ha j y hy, hc j y hy]⟩
      zero_mem' := ⟨0, fun j y _ => by rw [cst, map_zero, gs_zero _ y ⊤ trivial, zero_mul, zero_mul]⟩
      smul_mem' := fun r c ⟨a, ha⟩ => ⟨r * a, fun j y hy => by
        rw [smul_eq_mul, cst_mul, cst_mul, _root_.mul_assoc, ha j y hy, _root_.mul_assoc]⟩ }
  have top : I = ⊤ := by
    by_contra hne
    obtain ⟨p, hp, hI⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨t₁, m₁, h₁⟩ := loc p
    obtain ⟨c, hc, -⟩ := h₁ s'
    obtain ⟨⟨a, q⟩, hq⟩ := IsLocalization.surj p.primeCompl c
    let g : ∀ j, Γ(t'.G.left, t'.PP.L.U j) := fun j => constFn t'.G.hom _ q.1 * s'.f j + constFn t'.G.hom _ (-a) * σ'.f j
    have gv : ∀ {Z : Scheme.{0}} (r : Z ⟶ t'.G.left) z j, r z ∈ t'.PP.L.U j → gs r z _ (g j) =
        cst (r ≫ t'.G.hom) z q.1 * gs r z _ (s'.f j) + cst (r ≫ t'.G.hom) z (-a) * gs r z _ (σ'.f j) := fun r z j h => by
      rw [← gs_constFn _ _ r z h, ← gs_constFn _ _ r z h, ← gs_mul r z _ h, ← gs_mul r z _ h, gs_eq r z _ h, gs_eq r z _ h,
        gs_eq r z _ h, map_add, map_add]
    choose j hj using fun y : t'.G.left => exists_chart t'.PP.isLB y
    choose V hV hyV hVU using fun y : t'.G.left => exists_isAffineOpen_mem_and_subset (hj y)
    have kill : ∀ y, ∃ r ∈ p.primeCompl, ∀ z ∈ V y, cst t'.G.hom z r * gs (𝟙 _) z _ (g (j y)) = 0 := fun y => by
      obtain ⟨r, hr, h⟩ := loc_ker p.primeCompl m₁.cart.1 (hV y) (resG _ (hVU y) (g (j y))) fun z hz => by
        rw [show gs m₁.φ z (V y) (resG _ (hVU y) (g (j y))) = _ from gs_res m₁.φ z (hVU y) hz _, gv _ z _ (hVU y hz),
          hc z _ (hVU y hz), m₁.cart.1.w, cst_comp, cst_comp, ← _root_.mul_assoc, ← cst_mul, ← add_mul, mul_comm _ c, hq, map_neg]
        have : cst t₁.G.hom z (algebraMap K (Localization.AtPrime p) a) + cst t₁.G.hom z (-algebraMap K _ a) = 0 := by
          rw [cst, cst, gs_eq _ z ⊤ trivial, gs_eq _ z ⊤ trivial, map_neg, map_neg, map_neg, add_neg_cancel]
        rw [this, zero_mul]
      exact ⟨r, hr, fun z hz => (congrArg _ (gs_res (𝟙 _) z (hVU y) hz _).symm).trans (h z hz)⟩
    choose r hr hk using kill
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun y => (V y : Set t'.G.left)) (fun y => (V y).2)
      fun y _ => Set.mem_iUnion.2 ⟨y, hyV y⟩
    refine p.primeCompl.mul_mem (p.primeCompl.prod_mem fun y (_ : y ∈ F) => hr y) q.2
      (hI ⟨(∏ y ∈ F, r y) * a, fun i z hz => ?_⟩)
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ z))
    have k := hk y z hzy
    rw [gv _ z _ (hVU y hzy), Category.id_comp, gs_compat s' (𝟙 _) z (hVU y hzy) hz, gs_compat σ' (𝟙 _) z (hVU y hzy) hz] at k
    have n₀ : cst t'.G.hom z a + cst t'.G.hom z (-a) = 0 := by
      rw [← cadd, add_neg_cancel, cst, map_zero, gs_zero _ z ⊤ trivial]
    simp only [← Finset.mul_prod_erase F r hy, cst_mul]
    refine (Units.mul_right_inj (gm (𝟙 _) z (t'.PP.L.U (j y) ⊓ t'.PP.L.U i) (t'.PP.L.g (j y) i))).1 ?_
    rw [eq_neg_of_add_eq_zero_right n₀] at k
    linear_combination (cst t'.G.hom z (∏ x ∈ F.erase y, r x)) * k
  obtain ⟨a, ha⟩ : (1 : K) ∈ I := top ▸ Submodule.mem_top
  have ea := (sec_eq_iff _ _ _ _).2 fun j y hy => ((_root_.one_mul _).symm.trans (congrArg (· * _) (cst_one _ _).symm)).trans
    (ha j y hy)
  refine ⟨a, ea, fun a' h' => Chart.eq_of_loc fun p _ => ?_⟩
  obtain ⟨t₁, m₁, h₁⟩ := loc p
  have k : ∀ c, (∀ i, s'.f i = constFn t'.G.hom _ c * σ'.f i) → ∀ y j, m₁.φ y ∈ t'.PP.L.U j →
      gs m₁.φ y _ (s'.f j) = cst t₁.G.hom y (algebraMap K _ c) * gs m₁.φ y _ (σ'.f j) := fun c h y j hj => by
    rw [h, gs_mul _ y _ hj, gs_constFn _ _ _ y hj, m₁.cart.1.w, cst_comp]
  exact (h₁ s').unique (k _ h') (k _ ea)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
