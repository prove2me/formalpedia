-- Prove2me | solution 1 for GlobalTheory.T.hodge_tate_free_flag_lattice_upper
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:04:47.595997+00:00
-- url     : https://prove2.me/submissions/07f448bf-4386-462d-ab0c-5a10db51c850

import Mathlib
import Definitions.hex_0f.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeFlagLatticeUpper
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_9a.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeFlagLatticeUpperStatement
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_01.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_epi_spMap_field
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_spMap_comp_of
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_45.hex_5f.Thm_P2M_PositivityTheory_HtPt_Famproj_factor_om__508f9c191959
import Theorems.hex_d4.hex_38.Thm_P2M_PositivityTheory_HtPt_Famproj_om__fg_2dddc809d681
import Theorems.hex_39.hex_a2.Thm_PositivityTheory_HtPt_Famproj_exists_den
import Theorems.hex_66.hex_ce.Thm_PositivityTheory_HtPt_Famproj_exists_diff_gen
import Theorems.hex_cc.hex_d7.Thm_PositivityTheory_HtPt_Famproj_exists_label
import Theorems.hex_c2.hex_58.Thm_PositivityTheory_HtPt_Famproj_factor_of_frame
import Theorems.hex_58.hex_19.Thm_PositivityTheory_HtPt_Famproj_factor_omHT
import Theorems.hex_bf.hex_a0.Thm_PositivityTheory_HtPt_Famproj_nonempty_equiv_dual
import Theorems.hex_0c.hex_0e.Thm_PositivityTheory_HtPt_Famproj_projective_of_factor
import Theorems.hex_97.hex_d6.Thm_PositivityTheory_HtPt_Famproj_regAt_loc
import Theorems.hex_d7.hex_c4.Thm_PositivityTheory_HtPt_Hcptgen_hcpt_generic
import Theorems.hex_dc.hex_80.Thm_PositivityTheory_HtPt_Htat_Lev_exists_ef_one
import Theorems.hex_e9.hex_9c.Thm_PositivityTheory_HtPt_Htat_Lev_onto_of_count
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_52.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_H1_commIsOf_move
import Theorems.hex_56.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_H1_commIsOf_unique
import Theorems.hex_4d.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_theta_move
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
private theorem gm_unitRes' {S : Scheme} {T : Over S} (V : T.left.Opens) {Z : Scheme}
    (r : Z ⟶ (Out.overRes V).left) (z : Z) (a : (↑(T.left.presheaf.obj (Opposite.op ⊤)))ˣ) :
    gm r z ⊤ (Out.unitRes V a) = gm (r ≫ V.ι) z ⊤ a :=
  gm_pull r V.ι z ⊤ trivial a
end GlobalTheory.CompanionTheory.Ar
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
private theorem unitOn_units_map {k M : Type} [Field k] [Field M] (j : k →+* M) (c : kˣ) :
    unitOn (Units.map j.toMonoidHom c) = Units.map (spMap j).appTop.hom (unitOn c) := by
  ext
  show (Scheme.ΓSpecIso (CommRingCat.of M)).inv.hom (j c) =
    (Spec.map (CommRingCat.ofHom j)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)
  exact congrArg (fun g => g.hom (c : k)) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom j))
end GlobalTheory.CompanionTheory.Ar
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
theorem weilIs_fieldExt : ∀ {X : Scheme.{0}} (G : Over X) [GrpObj G] [IsCommMonObj G] (L : LB G.left), L.IsLB → ∀ (k M : Type) [Field k] [Field M] (j : k →+* M) (q : Sp k ⟶ X) (q' : Sp M ⟶ X), q' = spMap j ≫ q → ∀ (n : ℤ) (x y : Over.mk q ⟶ G) (x' y' : Over.mk q' ⟶ G), x'.left = spMap j ≫ x.left → y'.left = spMap j ≫ y.left → ∀ (c : kˣ) (c' : Mˣ), Out.WeilIs G L n x y (unitOn c) → Out.WeilIs G L n x' y' (unitOn c') → c' = Units.map j.toMonoidHom c := by
  intro X G _ _ L hL k M _ _ j q q' hq n x y x' y' hx hy c c' h1 h2
  let p' : (Over.mk q').left := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum M)
  obtain ⟨V', hpV', -, H2⟩ := h2 p'
  obtain ⟨V, hpV, ⟨θx₀, θy₀, hθx₀, hθy₀⟩, H1'⟩ := h1 ((spMap j).base p')
  have H1 := H1' θx₀ θy₀ hθx₀ hθy₀
  have key : ∀ I : Ideal k, I.IsPrime → I = ⊥ := fun I _ => Ideal.eq_bot_of_prime I
  have hall : ∀ z : (Over.mk q).left, z ∈ V := by
    intro z
    have hz : z = (spMap j).base p' := by
      apply PrimeSpectrum.ext
      exact (key z.asIdeal z.isPrime).trans (key _ ((spMap j).base p').isPrime).symm
    rw [hz]; exact hpV
  let τ : (Out.overRes V').left ⟶ (Out.overRes V).left :=
    IsOpenImmersion.lift V.ι (V'.ι ≫ spMap j) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact hall _)
  have hτι : τ ≫ V.ι = V'.ι ≫ spMap j := IsOpenImmersion.lift_fac _ _ _
  have hτ : τ ≫ (Out.overRes V).hom = (Out.overRes V').hom ≫ 𝟙 X := by
    change τ ≫ (V.ι ≫ q) = (V'.ι ≫ q') ≫ 𝟙 X
    rw [← Category.assoc, hτι, hq]
    simp
  haveI : IsMonHom (Iso.refl G).hom := by
    show IsMonHom (𝟙 G)
    infer_instance
  have hp : IsGrpPullback G G (𝟙 X) (𝟙 G.left) :=
    (isGrpPullback_of_iso (Iso.refl G)).congr rfl (by simp)
  obtain ⟨w, hw⟩ : LBIso L (L.pull (𝟙 G.left)) :=
    LBIso.chartPull (chartPullId L) (chartPullPull L (𝟙 _) (𝟙 _) rfl) (GlobalTheory.PolBaseChange.lbIso_refl hL)
  have hxpt : τ ≫ θx₀.pt.left = (Out.overResι V' ≫ x').left ≫ 𝟙 G.left := by
    rw [hθx₀]
    change τ ≫ (V.ι ≫ x.left) = (V'.ι ≫ x'.left) ≫ 𝟙 G.left
    rw [hx, Category.comp_id, ← Category.assoc τ, hτι, Category.assoc]
  have hypt : τ ≫ θy₀.pt.left = (Out.overResι V' ≫ y').left ≫ 𝟙 G.left := by
    rw [hθy₀]
    change τ ≫ (V.ι ≫ y.left) = (V'.ι ≫ y'.left) ≫ 𝟙 G.left
    rw [hy, Category.comp_id, ← Category.assoc τ, hτι, Category.assoc]
  obtain ⟨θx, hθx, hPx⟩ := ReciprocityTheory.ChartRestriction.G.H1.exists_theta_move hp τ hτ hL hL w hw n (Out.overResι V' ≫ x') θx₀ hxpt
  obtain ⟨θy, hθy, hPy⟩ := ReciprocityTheory.ChartRestriction.G.H1.exists_theta_move hp τ hτ hL hL w hw n (Out.overResι V' ≫ y') θy₀ hypt
  have hgm : ∀ (Z : Scheme) (r : Z ⟶ (Out.overRes V').left) (z : Z),
      gm (r ≫ τ) z ⊤ (Out.unitRes V (unitOn c)) =
        gm r z ⊤ (Out.unitRes V' (unitOn (Units.map j.toMonoidHom c))) := by
    intro Z r z
    rw [gm_unitRes', gm_unitRes', unitOn_units_map]
    erw [gm_pull (r ≫ V'.ι) (spMap j) z ⊤ trivial (unitOn c)]
    rw [Category.assoc, hτι, Category.assoc]
  have HC := ReciprocityTheory.ChartRestriction.G.H1.commIsOf_move hp τ hτ hL hL w n θx₀ θy₀ θx θy
    (by rw [hθx]; exact hxpt) (by rw [hθy]; exact hypt) hPx hPy _ _ hgm H1
  have HC2 := H2 θx θy hθx hθy
  have heq := ReciprocityTheory.ChartRestriction.G.H1.commIsOf_unique hL θx θy _ _ HC2 HC
  let pt : (Out.overRes V').left := ⟨p', hpV'⟩
  have e := (gm_unitRes' V' (𝟙 (Out.overRes V').left) pt (unitOn c')).symm.trans
    ((congrArg (gm (𝟙 (Out.overRes V').left) pt ⊤) heq).trans
      (gm_unitRes' V' (𝟙 (Out.overRes V').left) pt _))
  have e' := (gm_val (𝟙 (Out.overRes V').left ≫ V'.ι) pt ⊤ trivial (unitOn c')).symm.trans
    ((congrArg Units.val e).trans
      (gm_val (𝟙 (Out.overRes V').left ≫ V'.ι) pt ⊤ trivial _))
  apply Units.ext
  refine (RingHom.injective
    (((Out.overRes V').left.presheaf.germ ((TopologicalSpace.Opens.map (𝟙 (Out.overRes V').left ≫ V'.ι).base).obj ⊤)
      pt trivial).hom.comp
      (((𝟙 (Out.overRes V').left ≫ V'.ι).app ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of M)).inv.hom))) ?_
  have e'' := by simpa [unitOn] using e'
  exact e''
end GlobalTheory.CompanionTheory.Ar
end
end
section
noncomputable section
namespace PositivityTheory.HtPt.Htat
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open GlobalTheory.CompanionTheory.Ar ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
theorem push {S : Scheme.{0}} (t : SAB H S) {k K : Type} [Field k] [Field K] (j : k →+* K) (q : Sp k ⟶ S)
    (q' : Sp K ⟶ S) (hq : q' = spMap j ≫ q)
    (I : TateIso D k (Over.mk q ⟶ t.G) (fun a g => g ≫ t.act.act a)
      (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c)))
    (J : TateIso D K (Over.mk q' ⟶ t.G) (fun a g => g ≫ t.act.act a)
      (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c))) :
    ∃ I' : TateIso D K (Over.mk q' ⟶ t.G) (fun a g => g ≫ t.act.act a)
      (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c)),
      (∀ n, (I'.ζ n : K) = j (I.ζ n)) ∧ ∀ n a, (I'.ev n a).left = spMap j ≫ (I.ev n a).left := by
  subst hq
  have : Module.Finite (𝓞 E) D.La := D.fin
  have : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
  have : Epi (spMap j) := WeilObj.epi_spMap_field k K j
  let ψ := WeilObj.extPt q j
  have inj : ∀ x x' : Over.mk q ⟶ t.G, ψ ≫ x = ψ ≫ x' → x = x' := fun x x' h => by
    have h' : spMap j ≫ x.left = spMap j ≫ x'.left := congrArg CommaMorphism.left h
    exact Over.OverMorphism.ext ((cancel_epi (spMap j)).1 h')
  have hadd : ∀ n a b, ψ ≫ I.ev n (a + b) = (ψ ≫ I.ev n a) * (ψ ≫ I.ev n b) := fun n a b => by
    rw [I.add, comp_mul]
  have hker : ∀ n, 0 < n → ∀ a, ψ ≫ I.ev n a = 1 ↔ ∃ b, a = n • b := fun n hn a => by
    rw [← I.ker n hn a]
    exact ⟨fun h => inj _ _ (by rw [h, MonObj.comp_one]), fun h => by rw [h, MonObj.comp_one]⟩
  have ht : ∀ n, 0 < n → ∀ a, (ψ ≫ I.ev n a) ^ n = 1 := fun n hn a => by
    rw [← MonObj.comp_pow, (I.onto n hn _).2 ⟨a, rfl⟩, MonObj.comp_one]
  refine ⟨{ ζ := fun n => Units.map j.toMonoidHom (I.ζ n)
            ζ_prim := fun n hn => (I.ζ_prim n hn).map_of_injective (Units.map_injective j.injective)
            ζ_pow := fun n m hn hm => by rw [← map_pow, I.ζ_pow n m hn hm]
            ev := fun n a => ψ ≫ I.ev n a
            add := hadd
            lin := fun n c a => by rw [I.lin, Category.assoc]
            ker := hker
            onto := fun n hn x => ⟨onto_of_count n hn (J.ev n) _ (J.add n) (J.ker n hn) (J.onto n hn) (hadd n)
              (hker n hn) (ht n hn) x, by rintro ⟨a, rfl⟩; exact ht n hn a⟩
            tower := fun n m hn hm a => by rw [← MonObj.comp_pow, I.tower n m hn hm]
            isom := fun n hn a b => ?_ }, fun n => rfl, fun n a => rfl⟩
  obtain ⟨a', ha'⟩ := (J.onto n hn _).1 (ht n hn a)
  obtain ⟨b', hb'⟩ := (J.onto n hn _).1 (ht n hn b)
  have h1 := J.isom n hn a' b'
  rw [ha', hb'] at h1
  have h2 := weilIs_fieldExt t.G t.PP.L t.PP.isLB k K j q _ rfl n _ _ _ _ rfl rfl _ _ (I.isom n hn a b) h1
  rw [h2, map_zpow] at h1
  exact h1
end Lev
end PositivityTheory.HtPt.Htat
end
end
section
noncomputable section
namespace PositivityTheory.HtPt.Htat
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open GlobalTheory.CompanionTheory.Ar ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem level_param : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (S : Scheme.{0}) (t : SAB H S) (Ω : Type) [Field Ω] [CharZero Ω] (ξ : Sp Ω ⟶ S) (n : ℕ), 1 ≤ n → 0 < D.p + D.q → IsProper (Limits.pullback.snd t.G.hom ξ) → (∀ (k : Type) [Field k] (f : Ω →+* k) (g : Over.mk (spMap f ≫ ξ) ⟶ t.G), g ^ n = 1 → ∃ x : Over.mk ξ ⟶ t.G, g.left = spMap f ≫ x.left) → (∀ (k : Type) [Field k] [IsAlgClosed k] (f : Ω →+* k), Nonempty (TateIso D k (Over.mk (spMap f ≫ ξ) ⟶ t.G) (fun a g => g ≫ t.act.act a) (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c)))) → ∃ (ev : D.La → (Over.mk ξ ⟶ t.G)) (ζ₀ : Ωˣ), IsPrimitiveRoot ζ₀ n ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (f : Ω →+* k), ∃ I : TateIso D k (Over.mk (spMap f ≫ ξ) ⟶ t.G) (fun a g => g ≫ t.act.act a) (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c)), (I.ζ n : k) = f ζ₀ ∧ ∀ a, (I.ev n a).left = spMap f ≫ (ev a).left := by
  intro E _ _ _ H D S t Ω _ _ ξ n hn hpq _ hfull hT
  obtain ⟨I⟩ := hT (AlgebraicClosure Ω) (algebraMap Ω _)
  choose ev hev using fun a => hfull (AlgebraicClosure Ω) (algebraMap Ω _) (I.ev n a) ((I.onto n hn _).2 ⟨a, rfl⟩)
  have hζ : ∃ z : Ω, algebraMap Ω (AlgebraicClosure Ω) z = I.ζ n := by
    obtain ⟨a, b, hab⟩ := Lev.exists_ef_one D hpq
    have h0 := I.isom n hn a b
    rw [hab, zpow_one] at h0
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := Ω) (I.ζ n : AlgebraicClosure Ω)).2 fun σ => ?_
    have hσ : spMap (σ : AlgebraicClosure Ω →+* AlgebraicClosure Ω) ≫ spMap (algebraMap Ω (AlgebraicClosure Ω)) =
        spMap (algebraMap Ω (AlgebraicClosure Ω)) := by
      rw [← WeilObj.spMap_comp_of]
      exact congrArg spMap (RingHom.ext fun x => σ.commutes x)
    have h2 := weilIs_fieldExt t.G t.PP.L t.PP.isLB _ _ (σ : AlgebraicClosure Ω →+* AlgebraicClosure Ω) _ _
      (by rw [← Category.assoc, hσ]) n _ _ _ _ (by rw [hev, ← Category.assoc, hσ])
      (by rw [hev, ← Category.assoc, hσ]) _ _ h0 h0
    exact (congrArg Units.val h2).symm
  obtain ⟨z, hz⟩ := hζ
  have hz0 : z ≠ 0 := fun h => (I.ζ n).ne_zero (by rw [← hz, h, map_zero])
  refine ⟨ev, Units.mk0 z hz0, ?_, fun k _ _ f => ?_⟩
  · refine IsPrimitiveRoot.coe_units_iff.1 ?_
    refine IsPrimitiveRoot.of_map_of_injective (f := algebraMap Ω (AlgebraicClosure Ω)) ?_ (RingHom.injective _)
    rw [Units.val_mk0, hz]
    exact IsPrimitiveRoot.coe_units_iff.2 (I.ζ_prim n hn)
  · let _ : Algebra Ω k := f.toAlgebra
    let j : AlgebraicClosure Ω →ₐ[Ω] k := IsAlgClosed.lift
    have hj : spMap f = spMap j.toRingHom ≫ spMap (algebraMap Ω (AlgebraicClosure Ω)) := by
      rw [← WeilObj.spMap_comp_of]
      exact congrArg spMap (RingHom.ext fun x => (j.commutes x).symm)
    obtain ⟨J⟩ := hT k f
    obtain ⟨I', h1, h2⟩ := Lev.push D t j.toRingHom _ (spMap f ≫ ξ) (by rw [hj, Category.assoc]) I J
    refine ⟨I', ?_, fun a => ?_⟩
    · rw [h1, ← hz]
      exact j.commutes z
    · rw [h2, hev, ← Category.assoc, ← hj]
end PositivityTheory.HtPt.Htat
end
end
section
noncomputable section
namespace PositivityTheory.HtPt.Famproj
open CategoryTheory AlgebraicGeometry NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
set_option maxHeartbeats 800000
theorem family_proj : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (hpq : 0 < D.p + D.q) (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)) (Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)), IsHTFamily 𝔐 p o Dc → HTFree 𝔐 p → (∀ s, Module.Projective (chartRing o (mseg y) s.1) (Dc s).om' ∧ ∀ σ : E →+* Ω, Module.Projective (chartRing o (mseg y) s.1) ((Dc s).omHT σ)) ∧ (∀ σ : E →+* Ω, ∃ d : Ω, ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, ∃ ds : chartRing o (mseg y) s.1, (ds : Ω) = d ∧ GeneratesDiff σ ds) ∧ ∃ κ : Ω, IsCp p κ ∧ ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, κ ∈ chartRing o (mseg y) s.1 := by
  intro E _ _ _ H D l Xo c O _ β Y S Ω _ K _ J _ y 𝔐 p hp hpS hpq o _ _ ho Dc hF hfree
  obtain ⟨hchar, -, hprop, htate, -, -, hch⟩ := Hcptgen.hcpt_generic E H D l Xo c O β Y S Ω K J y 𝔐 p hpS o ho

  have hint : ∀ s, mseg y s ≠ 0 → ∀ z : Ω, IsIntegral ℤ z → z ∈ chartRing o (mseg y) s := fun s hs z hz => by
    obtain ⟨-, h1, h2, -⟩ := hch s hs
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := chartRing o (mseg y) s) hz.tower_top
    exact a.2
  have hσ : ∀ s, mseg y s ≠ 0 → ∀ (σ : E →+* Ω) (z : 𝓞 E), σ z ∈ chartRing o (mseg y) s := fun s hs σ z =>
    hint s hs _ (map_isIntegral_int σ (RingOfIntegers.isIntegral_coe z))

  have hunit : ∀ s (r : ℤ), ¬ (p : ℤ) ∣ r → ∃ u : chartRing o (mseg y) s, u * r = 1 := fun s r hr => by
    have hr0 : r ≠ 0 := fun h => hr (h ▸ dvd_zero _)
    obtain ⟨u, hu⟩ := (ho _).2 ⟨r.sign, r.natAbs, fun h => hr (Int.natCast_dvd.2 h), rfl⟩
    refine ⟨⟨_, (chartRing o (mseg y) s).algebraMap_mem u⟩, Subtype.ext ?_⟩
    have h1 : ((r.natAbs : ℕ) : Ω) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.2 hr0
    have h2 : ((r.sign : ℤ) : Ω) * r = (r.natAbs : ℕ) := by
      rw [← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
    simp only [MulMemClass.coe_mul, hu, SubringClass.coe_intCast, OneMemClass.coe_one]
    rw [div_mul_eq_mul_div, h2, div_self h1]
  have hnm : ∀ s (m : Ideal (chartRing o (mseg y) s)), m.IsPrime → (p : chartRing o (mseg y) s) ∉ m →
      ∀ n : ℤ, n ≠ 0 → (n : chartRing o (mseg y) s) ∉ m := fun s m hm hpm n hn hnm => by
    obtain ⟨k, r, hr, rfl⟩ := WfDvdMonoid.max_power_factor' hn
      (show ¬ IsUnit (p : ℤ) from (Nat.prime_iff_prime_int.1 hp.out).not_isUnit)
    obtain ⟨u, hu⟩ := hunit s r hr
    push_cast at hnm
    rcases hm.mem_or_mem hnm with h | h
    · exact hpm (hm.mem_of_pow_mem _ h)
    · exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (hu ▸ m.mul_mem_left u h))

  have hpt : ∀ s, mseg y s ≠ 0 → ∀ m : Ideal (chartRing o (mseg y) s), m.IsPrime → (p : chartRing o (mseg y) s) ∈ m →
      ∃ q : Cpt 𝔐.ξ, InChart 𝔐.ξ (mseg y) s q ∧ InFibre 𝔐.ξ p q ∧ ∀ r ∈ regAt 𝔐.ξ q, ∃ t ∉ m,
        ∃ a : chartRing o (mseg y) s, algebraMap _ Ω t * r = algebraMap _ Ω a := fun s hs m hm hpm => by
    obtain ⟨-, -, -, x, hx, hr⟩ := hch s hs
    have hl := regAt_loc (algebraMap (chartRing o (mseg y) s) Ω) Subtype.val_injective x hx ⟨m, hm⟩ (𝔐.all _)
    refine ⟨⟨x ⟨m, hm⟩, 𝔐.all _⟩, ((hr _).1 ⟨_, rfl⟩).1, ?_, hl⟩
    rintro ⟨h0, -, h1⟩
    obtain ⟨t, ht, a, ha⟩ := hl _ h1
    refine ht ?_
    have : t = a * p := Subtype.ext (by
      change (t : Ω) * _ = (a : Ω) at ha
      simp only [MulMemClass.coe_mul, SubringClass.coe_natCast, ← ha]
      field_simp)
    exact this ▸ m.mul_mem_left a hpm
  refine ⟨fun s => ?_, fun σ => ?_, ?_⟩
  · have hN := (hch s.1 s.2).1
    refine ⟨projective_of_factor fun m hm => ?_, fun σ => ?_⟩
    · have := hm.isPrime
      by_cases hpm : (p : chartRing o (mseg y) s.1) ∈ m
      · obtain ⟨q, hq, hq', hR⟩ := hpt s.1 s.2 m this hpm
        obtain ⟨U, hU, b, -, hb⟩ := hfree.1 q hq'
        obtain ⟨hb1, hb2⟩ := hb q hq' hU
        exact factor_of_frame Subtype.val_injective m _ hR _ (om'_fg _) b hb1
          ((hF.om'_loc s q hq hq').symm.trans hb2)
      · exact factor_om' _ m hpm
    · obtain ⟨s', hs'⟩ := exists_label c 𝔐.cst σ
      obtain ⟨e⟩ := nonempty_equiv_dual (𝔐.ρ.comp (H.bar : 𝓞 E →+* 𝓞 E)) (Dc s).ρΩ (hF.act s) σ (Dc s).om'
        (𝔐.Vgen s') (by
          ext x
          rw [LatBasic.mem_eigSp]
          simp only [HodgeCpt.Vgen, GlobalTheory.CompanionTheory.Ar.eigSp, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
            sub_eq_zero, LinearMap.smul_apply, LinearMap.id_apply]
          refine ⟨fun h a => (h (H.bar a)).trans (congrArg (· • x) (hs' a)), fun h a => ?_⟩
          obtain ⟨a, rfl⟩ := H.bar.surjective a
          exact (h a).trans (congrArg (· • x) (hs' a).symm))
      refine projective_of_factor fun m hm => ?_
      have := hm.isPrime
      by_cases hpm : (p : chartRing o (mseg y) s.1) ∈ m
      · obtain ⟨q, hq, hq', hR⟩ := hpt s.1 s.2 m this hpm
        obtain ⟨U, hU, b, -, hb⟩ := hfree.2 s' q hq'
        obtain ⟨hb1, hb2⟩ := hb q hq' hU
        obtain ⟨N, i1, i2, i3, f, g, t, ht, hfg⟩ := factor_of_frame Subtype.val_injective m _ hR
          ((Dc s).om'.map ((𝔐.Vgen s').dualRestrict.restrictScalars _)) ((om'_fg _).map _) b hb1 (by
            rw [← hb2, Lat.map, hF.om'_loc s q hq hq', Submodule.map_span]
            rfl)
        exact ⟨N, i1, i2, i3, f ∘ₗ e.toLinearMap, e.symm.toLinearMap ∘ₗ g, t, ht, fun x => by
          change e.symm (g (f (e x))) = _
          rw [hfg, map_smul]
          exact congrArg (t • ·) (e.symm_apply_apply x)⟩
      · obtain ⟨n, hn, hz⟩ := exists_den E
        refine factor_omHT _ m hpm σ n (hnm _ m this hpm n hn) fun k => ?_
        obtain ⟨z, hz⟩ := hz k
        exact ⟨⟨_, hσ s.1 s.2 σ z⟩, by
          change σ z = _
          rw [← hz]; simp⟩
  · obtain ⟨δ, hδ, r, hr, h⟩ := exists_diff_gen E p
    refine ⟨σ δ, fun s => ⟨⟨_, hσ s.1 s.2 σ δ⟩, rfl, le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)⟩⟩
    · rintro _ rfl
      exact ⟨δ, hδ, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := h x hx
      obtain ⟨u, hu⟩ := hunit s.1 r hr
      refine Submodule.mem_span_singleton.2 ⟨u * ⟨_, hσ s.1 s.2 σ z⟩, ?_⟩
      have h1 : (r : Ω) * σ x = σ z * σ δ := by simpa using congrArg (fun w : 𝓞 E => σ w) hz
      have h2 : (u : Ω) * r = 1 := by simpa using congrArg Subtype.val hu
      change (u : Ω) * σ z * σ δ = σ x
      rw [mul_assoc, ← h1, ← mul_assoc, h2, one_mul]
  · unfold IsCp
    split_ifs with h2
    · exact ⟨4, rfl, fun s => ofNat_mem _ 4⟩
    · obtain ⟨-, ζ, hζ, -⟩ := Htat.level_param E H D 𝔐.X 𝔐.t Ω 𝔐.ξ (p ^ 𝔐.R p)
        (Nat.one_le_pow _ _ hp.out.pos) hpq hprop (𝔐.tors p hpS) htate
      have hR := 𝔐.R_ge p hpS
      have h1 : IsPrimitiveRoot ((ζ : Ω) ^ p ^ (𝔐.R p - 1)) p :=
        (IsPrimitiveRoot.coe_units_iff.2 hζ).pow (pow_pos hp.out.pos _)
          (by rw [← pow_succ]; congr 1; omega)
      exact ⟨_, ⟨_, h1, rfl⟩, fun s => sub_mem (hint s.1 s.2 _ (h1.isIntegral hp.out.pos)) (one_mem _)⟩
end PositivityTheory.HtPt.Famproj
end
end
section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
namespace GlobalTheory.CompanionTheory.Ar.HT
theorem family_proj : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (hpq : 0 < D.p + D.q) (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)) (Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)), IsHTFamily 𝔐 p o Dc → HTFree 𝔐 p → (∀ s, Module.Projective (chartRing o (mseg y) s.1) (Dc s).om' ∧ ∀ σ : E →+* Ω, Module.Projective (chartRing o (mseg y) s.1) ((Dc s).omHT σ)) ∧ (∀ σ : E →+* Ω, ∃ d : Ω, ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, ∃ ds : chartRing o (mseg y) s.1, (ds : Ω) = d ∧ GeneratesDiff σ ds) ∧ ∃ κ : Ω, IsCp p κ ∧ ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, κ ∈ chartRing o (mseg y) s.1 :=
  @PositivityTheory.HtPt.Famproj.family_proj
end GlobalTheory.CompanionTheory.Ar.HT
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime] (hpS : p ∈ S) (hpq : 0 < D.p + D.q) (o : Type) [CommRing o] [Algebra o Ω] (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω)) (Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)), IsHTFamily 𝔐 p o Dc → HTFree 𝔐 p → (∀ s, Module.Projective (chartRing o (mseg y) s.1) (Dc s).om' ∧ ∀ σ : E →+* Ω, Module.Projective (chartRing o (mseg y) s.1) ((Dc s).omHT σ)) ∧ (∀ σ : E →+* Ω, ∃ d : Ω, ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, ∃ ds : chartRing o (mseg y) s.1, (ds : Ω) = d ∧ GeneratesDiff σ ds) ∧ ∃ κ : Ω, IsCp p κ ∧ ∀ s : {s : ∀ k, J k // mseg y s ≠ 0}, κ ∈ chartRing o (mseg y) s.1 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.family_proj | exact GlobalTheory.CompanionTheory.Ar.HT.family_proj | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.family_proj <;> assumption)
