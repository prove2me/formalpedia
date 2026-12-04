-- Prove2me | solution 1 for GlobalTheory.BundleExt.exists_local_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:28:44.23251+00:00
-- url     : https://prove2.me/submissions/1b21db42-63cc-4ea6-a29b-3cc38b5c41e8

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_8a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompletedPointOfThickenings
import Definitions.hex_81.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoAgreesOnCompletePointsStatement
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_99.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGeneric
import Theorems.hex_0f.hex_ed.Thm_GlobalTheory_BundleExt_gs_eq_of_germ
import Theorems.hex_e0.hex_c9.Thm_GlobalTheory_BundleExt_fn_ext_dense
import Theorems.hex_e1.hex_d4.Thm_GlobalTheory_BundleExt_exists_push
import Theorems.hex_5d.hex_18.Thm_GlobalTheory_RigidSections_exists_push
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ff.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_dvd_descend
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BundleExt
open TopologicalSpace
variable {X₀ X Y : Scheme.{0}}
namespace GlobalTheory.BundleExt
theorem _root_.solution [IsIntegral X] [IsLocallyNoetherian X] (q₀ : X₀ ⟶ X) [IsOpenImmersion q₀]
    (W : X₀.Opens) (hW : (W : Set X₀).Nonempty) (a : Γ(X₀, W)ˣ) (g : Y ⟶ X) [Flat g] (v : Γ(Y, ⊤)ˣ)
    (H : ∀ (Z : Scheme.{0}) (ρ : Z ⟶ Y) (r : Z ⟶ X₀), r ≫ q₀ = ρ ≫ g → ∀ z : Z, gm r z W a = gm ρ z ⊤ v)
    (p : Y) : ∃ (V : X.Opens) (c : Γ(X, V)ˣ), g p ∈ V ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ X₀) (z : Z),
      q₀ (r z) ∈ V → r z ∈ W → gm (r ≫ q₀) z V c = gm r z W a := by
  obtain ⟨a', ha'⟩ := exists_push q₀ W a
  obtain ⟨_, ⟨V, hV, rfl⟩, hpV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g p)) isOpen_univ
  replace hV : IsAffineOpen V := hV
  obtain ⟨w, hw⟩ := hW
  obtain ⟨y, hyV, hyW⟩ := nonempty_preirreducible_inter V.isOpen (q₀ ''ᵁ W).isOpen ⟨_, hpV⟩ ⟨_, w, hw, rfl⟩
  obtain ⟨d, hdW, hyd⟩ := hV.exists_basicOpen_le (⟨y, hyW⟩ : q₀ ''ᵁ W) hyV
  have hloc := hV.isLocalization_basicOpen d
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj d ((X.presheaf.map (homOfLE hdW).op).hom a'.val)
  have hpow : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (z : Z), f z ∈ V → gs f z V (d ^ n) = gs f z V d ^ n :=
    fun f z h => by simp only [gs_eq f z V h, map_pow]
  have hb' : ∀ {Z : Scheme.{0}} (f : Z ⟶ X) (z : Z), f z ∈ X.basicOpen d →
      gs f z _ a'.val * gs f z V (d ^ n) = gs f z V b := fun f z h => by
    rw [← map_pow] at hb
    have := congrArg (gs f z (X.basicOpen d)) hb
    rw [gs_mul f z _ h, gs_res f z hdW h] at this
    exact (congrArg _ (gs_res f z (X.basicOpen_le d) h _).symm).trans
      (this.trans (gs_res f z (X.basicOpen_le d) h _))
  have hdense : Dense (X.basicOpen d : Set X) := (X.basicOpen d).isOpen.dense ⟨y, hyd⟩
  have := Opens.isDominant_ι (X := X) hdense
  have : IsSchemeTheoreticallyDominant (X.basicOpen d).ι := .of_isDominant _
  have hr : Set.range (X.basicOpen d).ι ⊆ Set.range q₀ := by
    rw [Scheme.Opens.range_ι]
    intro x hx
    obtain ⟨u, -, hu⟩ := hdW hx
    exact ⟨u, hu⟩
  have e : (Y.presheaf.map (homOfLE (le_top : g ⁻¹ᵁ V ≤ ⊤)).op).hom v.val * (g.app V).hom (d ^ n) =
      (g.app V).hom b := by
    refine fn_ext_dense (X.basicOpen d).ι g fun Z ρ r z hρ hz => ?_
    have hl : (r ≫ IsOpenImmersion.lift q₀ _ hr) ≫ q₀ = ρ ≫ g := by
      rw [Category.assoc, IsOpenImmersion.lift_fac, hρ]
    have hzd : (ρ ≫ g) z ∈ X.basicOpen d := by rw [← hρ]; exact (r z).2
    have hzW : (r ≫ IsOpenImmersion.lift q₀ _ hr) z ∈ W := by
      rw [← q₀.preimage_image_eq W]
      show ((r ≫ IsOpenImmersion.lift q₀ _ hr) ≫ q₀) z ∈ q₀ ''ᵁ W
      rw [hl]; exact hdW hzd
    rw [gs_mul ρ z _ hz, gs_res ρ z _ hz, gs_pull ρ g z V hz, gs_pull ρ g z V hz, ← hb' _ z hzd,
      gs_unit ρ z ⊤ trivial, ← H Z ρ _ hl z, ← ha' Z _ z hzW, hl, gs_unit _ z _ (hdW hzd)]
  have e' : (gm (𝟙 Y) p ⊤ v).val * (g.stalkMap p).hom (gs (𝟙 X) (g p) V (d ^ n)) =
      (g.stalkMap p).hom (gs (𝟙 X) (g p) V b) := by
    have := congrArg (gs (𝟙 Y) p (g ⁻¹ᵁ V)) e
    have hp : (𝟙 Y : Y ⟶ Y) p ∈ g ⁻¹ᵁ V := hpV
    rwa [gs_mul _ p _ hp, gs_res _ p _ hp, gs_pull (𝟙 Y) g p V hpV, gs_pull (𝟙 Y) g p V hpV, Category.id_comp,
      gs_unit _ p ⊤ trivial, gs_stalkMap g p V hpV, gs_stalkMap g p V hpV] at this
  obtain ⟨c₀, hc₀⟩ := dvd_descend g p (Dvd.intro_left _ e')
  obtain ⟨c₁, hc₁⟩ := dvd_descend g p (a := gs (𝟙 X) (g p) V b) (b := gs (𝟙 X) (g p) V (d ^ n))
    (by rw [← e']; exact Units.mul_left_dvd.2 dvd_rfl)
  have hd0 : ∀ x ∈ V, gs (𝟙 X) x V (d ^ n) ≠ 0 := fun x hx h0 => by
    have h1 : gs (𝟙 X) x V (d ^ n) = gs (𝟙 X) x V 0 := by rw [h0, gs_eq _ x V hx, map_zero, map_zero]
    have h2 := gs_eq_of_germ hx hx h1 (𝟙 X) y hyV hyV
    have h3 : IsUnit (gs (𝟙 X) y V d) := by
      rw [gs_eq _ y V hyV]; exact (X.mem_basicOpen d y hyV).1 hyd
    rw [hpow _ y hyV, gs_eq _ y V hyV 0, map_zero, map_zero] at h2
    exact (h3.pow n).ne_zero h2
  have hu : IsUnit c₀ := by
    refine IsUnit.of_mul_eq_one c₁ (mul_left_cancel₀ (hd0 _ hpV) ?_)
    rw [← _root_.mul_assoc, ← hc₀, ← hc₁, _root_.mul_one]
  obtain ⟨U, hU, c, rfl⟩ := X.presheaf.germ_exist c₀
  have hpc : g p ∈ X.basicOpen c := (X.mem_basicOpen c _ hU).2 hu
  refine ⟨X.basicOpen c, (X.toRingedSpace.isUnit_res_basicOpen c).unit, hpc, fun Z r z h₁ h₂ => ?_⟩
  have hm : g p ∈ U ⊓ V := ⟨hU, hpV⟩
  have k : gs (𝟙 X) (g p) V b = gs (𝟙 X) (g p) (U ⊓ V) ((X.presheaf.map (homOfLE inf_le_right).op).hom (d ^ n) *
      (X.presheaf.map (homOfLE inf_le_left).op).hom c) := by
    rw [gs_mul (𝟙 X) (g p) _ hm, gs_res (𝟙 X) (g p) _ hm, gs_res (𝟙 X) (g p) _ hm, hc₀,
      gs_eq (𝟙 X) (g p) U hU]
    rfl
  obtain ⟨x, hxU, hxd⟩ := nonempty_preirreducible_inter U.isOpen (X.basicOpen d).isOpen ⟨_, hU⟩ ⟨_, hyd⟩
  have hxV := X.basicOpen_le d hxd
  have hxm : x ∈ U ⊓ V := ⟨hxU, hxV⟩
  have k' := gs_eq_of_germ hpV hm k (𝟙 X) x hxV hxm
  rw [gs_mul (𝟙 X) x _ hxm, gs_res (𝟙 X) x _ hxm, gs_res (𝟙 X) x _ hxm, ← hb' _ x hxd, _root_.mul_comm] at k'
  have k'' := gs_eq_of_germ (hdW hxd) hxU (mul_left_cancel₀ (hd0 x hxV) k') (r ≫ q₀) z ⟨_, h₂, rfl⟩
    (X.basicOpen_le c h₁)
  apply Units.ext
  rw [← ha' Z r z h₂, ← gs_unit (r ≫ q₀) z (q₀ ''ᵁ W) ⟨_, h₂, rfl⟩, k'']
  exact (gs_unit (r ≫ q₀) z (X.basicOpen c) h₁ _).symm.trans (gs_res (r ≫ q₀) z (X.basicOpen_le c) h₁ c)
end GlobalTheory.BundleExt
