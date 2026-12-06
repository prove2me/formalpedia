-- Prove2me | solution 1 for GlobalTheory.ThetaConst.exists_isLevWith_cover
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:28:17.279214+00:00
-- url     : https://prove2.me/submissions/4b55d42d-8173-4e6e-9546-9121be87501e

import Mathlib
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSection
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Theorems.hex_d3.hex_bf.Thm_GlobalTheory_FullLevel_finite_latMod
import Theorems.hex_70.hex_76.Thm_GlobalTheory_FullLevel_injective_of_local
import Theorems.hex_67.hex_b9.Thm_GlobalTheory_FullLevel_mk_eq_iff
import Theorems.hex_a0.hex_43.Thm_GlobalTheory_FullLevel_pow_eq_one
import Theorems.hex_38.hex_12.Thm_GlobalTheory_LevelFlat_exists_element
import Theorems.hex_45.hex_a7.Thm_GlobalTheory_LevelFlat_lin_of_generators
import Theorems.hex_fb.hex_54.Thm_GlobalTheory_ThetaConst_comp_halfPt
import Theorems.hex_79.hex_72.Thm_GlobalTheory_ThetaConst_dvd_EF_sub
import Theorems.hex_2b.hex_98.Thm_GlobalTheory_ThetaConst_exists_isLevWith_geometric
import Theorems.hex_6a.hex_cd.Thm_GlobalTheory_ThetaConst_halfPt_congr
import Theorems.hex_2c.hex_da.Thm_GlobalTheory_ThetaConst_halfPt_pow
import Theorems.hex_94.hex_bd.Thm_GlobalTheory_ThetaConst_unitOn_bijective
import Theorems.hex_5b.hex_fe.Thm_GlobalTheory_ThetaConst_weilIs_baseChange
import Theorems.hex_6f.hex_63.Thm_GlobalTheory_ThetaConst_weilIs_unique
import Theorems.hex_70.hex_3b.Thm_GlobalTheory_ThetaConst_zpow_congr
import Theorems.hex_a5.hex_a0.Thm_GlobalTheory_UnivPairing_weilIs_pow_eq_one
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_31.hex_c7.Thm_GlobalTheory_exists_flat_universal_torsion_tuple
import Theorems.hex_c7.hex_f0.Thm_GlobalTheory_faithfullyFlat_points_baseChange_descent
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
theorem solution {k : ℕ} (hk : k ∣ l.M) {S : Type} [CommRing S] (x0 : Sp S ⟶ Xo.X) {ζ : Sˣ}
    (hkS : IsUnit (k : S)) (hζ1 : ζ ^ k = 1)
    (hζ : ∀ (K : Type) [Field K] (χ : S →+* K), IsPrimitiveRoot (Units.map χ.toMonoidHom ζ) k) :
    ∃ (B : Type) (_ : CommRing B) (φ : S →+* B) (ev : LatMod Dw k → (ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G)),
      φ.FaithfullyFlat ∧ IsLevWith Xo k (Units.map φ.toMonoidHom ζ) (spMap φ ≫ x0) ev := by
  classical
  have hL := GlobalTheory.firstFiveLaws.1
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (by have := l.three_le; omega)
  haveI := FullLevel.finite_latMod (Dw := Dw) k hk0
  haveI := Fintype.ofFinite (LatMod Dw k)
  haveI := UnivPol.isLocallyNoetherian Xo
  choose r hr using Submodule.Quotient.mk_surjective (Ideal.span {(k : 𝓞 E)} • ⊤ : Submodule (𝓞 E) Dw.La)
  have hra : ∀ a, Dw.ModN k (r (Submodule.Quotient.mk a) - a) := fun a => (FullLevel.mk_eq_iff k _ _).1 (hr _)
  obtain ⟨s, hs⟩ : ∃ s : Finset (𝓞 E), AddSubgroup.closure (s : Set (𝓞 E)) = ⊤ :=
    (Module.Finite.iff_addGroup_fg.1 (inferInstance : Module.Finite ℤ (𝓞 E))).out
  obtain ⟨B, _, φ, w, hφ, hw, hU⟩ := exists_flat_universal_torsion_tuple hL E H Dw l Xo S x0 k hk0 (LatMod Dw k)
  let P : LatMod Dw k → Prop := fun q => ∃ a ∈ (Mfr l • ⊤ : Submodule (𝓞 E) Dw.La), Submodule.Quotient.mk a = q
  obtain ⟨e, he, he'⟩ := LevelFlat.exists_element hL Xo B (spMap φ ≫ x0) k hk0
    (((LatMod Dw k × LatMod Dw k) ⊕ (s × LatMod Dw k)) ⊕ {q // P q}) {p : LatMod Dw k × LatMod Dw k // p.1 ≠ p.2}
    (Sum.elim (Sum.elim (fun p => w (p.1 + p.2)) fun p => w ((p.1 : 𝓞 E) • p.2)) fun q => w q.1)
    (Sum.elim (Sum.elim (fun p => w p.1 * w p.2) fun p => w p.2 ≫ Xo.univ.t.act.act p.1)
      fun q => halfPt Xo k _ (r q.1))
    (fun p => w p.1.1) (fun p => w p.1.2) (by rintro ((p | p) | p) <;> exact hw _)
    (by
      rintro ((p | p) | p)
      · show (w p.1 * w p.2) ^ k = 1
        rw [mul_pow, hw, hw, _root_.mul_one]
      · show (w p.2 ≫ Xo.univ.t.act.act p.1) ^ k = 1
        haveI := Xo.univ.t.act.hom p.1
        rw [← MonObj.pow_comp, hw, MonObj.one_comp]
      · exact halfPt_pow Xo hk _ _)
    (fun _ => hw _) (fun _ => hw _)
  have hex : ∀ a b : LatMod Dw k, ∃ u : Bˣ, WeilIs Xo.univ.t.G Xo.univ.t.PP.L k (w a) (w b) (unitOn u) ∧ u ^ k = 1 := by
    intro a b
    obtain ⟨u, hu, -⟩ := (hL.weil Xo.X (UnivPol.pol Xo) k _).1 (w a) (w b) (hw a) (hw b)
    have h1 := UnivPairing.weilIs_pow_eq_one hL.weil (UnivPol.pol Xo) k _ _ (hw a) (hw b) u hu
    obtain ⟨u, rfl⟩ := (unitOn_bijective B).2 u
    exact ⟨u, hu, (unitOn_bijective B).1 ((map_pow _ _ _).trans (h1.trans (map_one _).symm))⟩
  choose u hu hu1 using hex
  let v : LatMod Dw k × LatMod Dw k → Bˣ := fun p => u p.1 p.2 / Units.map φ.toMonoidHom ζ ^ Dw.EF (r p.1) (r p.2)
  have hζB : Units.map φ.toMonoidHom ζ ^ k = 1 := by rw [← map_pow, hζ1, map_one]
  have hv : ∀ p, (v p : B) ^ k = 1 := fun p => by
    rw [← Units.val_pow_eq_pow_val, div_pow, hu1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζB,
      one_zpow, div_one, Units.val_one]
  have hvχ : ∀ (T : Type) [CommRing T] (χ : B →+* T) p, χ (v p) = 1 ↔
      Units.map χ.toMonoidHom (u p.1 p.2) = Units.map (χ.comp φ).toMonoidHom ζ ^ Dw.EF (r p.1) (r p.2) := by
    intro T _ χ p
    have : Units.map χ.toMonoidHom (v p) =
        Units.map χ.toMonoidHom (u p.1 p.2) / Units.map (χ.comp φ).toMonoidHom ζ ^ Dw.EF (r p.1) (r p.2) := by
      rw [map_div, map_zpow]; rfl
    exact (Units.ext_iff (u := Units.map χ.toMonoidHom (v p)) (v := 1)).symm.trans (this ▸ div_eq_one)
  let d : B := e * ∏ p, ∑ i ∈ Finset.range k, (v p : B) ^ i
  let ρ : ∀ {T : Type} [CommRing T] (χ : B →+* T), ptO Xo (spMap (χ.comp φ) ≫ x0) ⟶ ptO Xo (spMap φ ≫ x0) :=
    fun χ => Over.homMk (spMap χ) (by
      show spMap χ ≫ spMap φ ≫ x0 = spMap (χ.comp φ) ≫ x0
      rw [spMap_comp, Category.assoc])
  have hρ : ∀ {T : Type} [CommRing T] (χ : B →+* T) (a b : ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G),
      spMap χ ≫ a.left = spMap χ ≫ b.left ↔ ρ χ ≫ a = ρ χ ≫ b := fun χ a b =>
    ⟨fun h => Over.OverMorphism.ext h, fun h => congrArg CommaMorphism.left h⟩
  let lo : B →+* Localization.Away d := algebraMap B (Localization.Away d)
  have hd : IsUnit (lo d) := IsLocalization.Away.algebraMap_isUnit d
  have hlo : IsUnit (lo e) := isUnit_of_dvd_unit (map_dvd lo (dvd_mul_right _ _)) hd
  obtain ⟨h1, -⟩ := he _ lo hlo
  have hadd : ∀ a b, ρ lo ≫ w (a + b) = (ρ lo ≫ w a) * (ρ lo ≫ w b) := fun a b => by
    rw [← MonObj.comp_mul]
    exact (hρ lo _ _).1 (h1 (Sum.inl (Sum.inl (a, b))))
  refine ⟨Localization.Away d, inferInstance, lo.comp φ, fun a => ρ lo ≫ w a, ?_, ⟨hadd, ?_, fun K _ χ a b hab => ?_⟩,
    fun a ha => ?_, fun a b => ?_⟩
  · refine faithfullyFlat_points_baseChange_descent.1 _ _ _
      (faithfullyFlat_points_baseChange_descent.2.1 _ _ φ d hφ) fun K _ _ ψ => ?_
    obtain ⟨ev, hev⟩ := exists_isLevWith_geometric Xo hk (spMap ψ ≫ x0) (hζ K ψ)
    obtain ⟨χ, hχ, hw'⟩ := hU K ψ ev (FullLevel.pow_eq_one Xo hev.1)
    subst hχ
    have hu' : ∀ j, ρ χ ≫ w j = ev j := fun j => Over.OverMorphism.ext (hw' j).symm
    have hχe : IsUnit (χ e) := by
      refine he' K χ ?_ fun p hp => p.2 ?_
      · rintro ((p | p) | p) <;> refine (hρ χ _ _).2 ?_
        · show ρ χ ≫ w (p.1 + p.2) = ρ χ ≫ (w p.1 * w p.2)
          rw [MonObj.comp_mul, hu', hu', hu', hev.1.1]
        · show ρ χ ≫ w ((p.1 : 𝓞 E) • p.2) = ρ χ ≫ w p.2 ≫ Xo.univ.t.act.act p.1
          rw [← Category.assoc, hu', hu', hev.1.2.1]
        · show ρ χ ≫ w p.1 = ρ χ ≫ halfPt Xo k _ (r p.1)
          obtain ⟨_, a, ha, rfl⟩ := p
          rw [hu', comp_halfPt, hev.2.1 a ha, halfPt_congr Xo hk _ (hra a)]
      · have := (hρ χ _ _).1 hp
        rw [hu', hu'] at this
        exact FullLevel.injective_of_local Xo hev.1 this
    have hχv : ∀ p, χ (v p) = 1 := fun p => (hvχ K χ p).2 (by
      have w1 := weilIs_baseChange Xo χ (ρ χ) rfl (hu p.1 p.2)
      have w2 := hev.2.2 (r p.1) (r p.2)
      rw [hu', hu'] at w1
      rw [hr, hr] at w2
      exact weilIs_unique Xo w1 w2)
    have hχd : IsUnit (χ d) := by
      rw [map_mul, map_prod]
      refine hχe.mul (IsUnit.prod_iff.2 fun p _ => ?_)
      simpa [hχv] using hkS.map (χ.comp φ)
    refine ⟨IsLocalization.Away.lift d hχd, ?_⟩
    rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp]
  · refine LevelFlat.lin_of_generators Xo.univ.t.act (fun a => ρ lo ≫ w a) hadd hs fun o ho a => ?_
    show ρ lo ≫ w (o • a) = (ρ lo ≫ w a) ≫ Xo.univ.t.act.act o
    rw [Category.assoc]
    exact (hρ lo _ _).1 (h1 (Sum.inl (Sum.inr (⟨o, ho⟩, a))))
  · by_contra hn
    refine (he K (χ.comp lo) (hlo.map χ)).2 inferInstance ⟨(a, b), hn⟩ ?_
    rw [spMap_comp, Category.assoc, Category.assoc]
    exact hab
  · exact ((hρ lo _ _).1 (h1 (Sum.inr ⟨_, a, ha, rfl⟩))).trans
      ((comp_halfPt Xo k _ _).trans (halfPt_congr Xo hk _ (hra a)))
  · let p : LatMod Dw k × LatMod Dw k := (Submodule.Quotient.mk a, Submodule.Quotient.mk b)
    have h2 : IsUnit (lo (∑ i ∈ Finset.range k, (v p : B) ^ i)) := isUnit_of_dvd_unit
      (map_dvd lo ((Finset.dvd_prod_of_mem (fun p => ∑ i ∈ Finset.range k, (v p : B) ^ i)
        (Finset.mem_univ p)).mul_left _)) hd
    have h3 := congrArg lo (geom_sum_mul (v p : B) k)
    rw [hv, sub_self, map_zero, map_mul, h2.mul_right_eq_zero, map_sub, map_one, sub_eq_zero] at h3
    have h4 := weilIs_baseChange Xo lo (ρ lo) rfl (hu p.1 p.2)
    rw [(hvχ _ lo p).1 h3, zpow_congr (by rw [← map_pow, hζ1, map_one]) (dvd_EF_sub (hra a) (hra b))] at h4
    exact h4
