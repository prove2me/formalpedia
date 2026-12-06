-- Prove2me | solution 1 for GlobalTheory.Ex.ClosurePoint.exists_full_of_closure_of_cosets
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:10:08.759814+00:00
-- url     : https://prove2.me/submissions/03d31db7-cdd6-47d2-9eeb-3be2327e5df3

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_8b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTraitSpecialisationOfMemClosureThetaPointsStatement
import Definitions.hex_68.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFullObjectOfThetaPointInAlgClosedSubfieldStatement
import Definitions.hex_2d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfThetaUnitInEveryCosetStatement
import Definitions.hex_96.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPointStatement
import Definitions.hex_b0.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemThetaPointsOfClosureCosetCondition
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_73.hex_37.Thm_GlobalTheory_Ex_ThetaDescent_appTop_fnA
import Theorems.hex_8c.hex_c6.Thm_GlobalTheory_Ex_ThetaDescent_appTop_injective
import Theorems.hex_cb.hex_3e.Thm_GlobalTheory_Ex_ThetaDescent_exists_embedding
import Theorems.hex_68.hex_d6.Thm_GlobalTheory_Ex_ThetaDescent_exists_spread
import Theorems.hex_62.hex_8f.Thm_GlobalTheory_Ex_ThetaDescent_exists_tateIso_of_level
import Theorems.hex_7e.hex_ca.Thm_GlobalTheory_Ex_ThetaDescent_fnA_bijective
import Theorems.hex_ba.hex_b6.Thm_GlobalTheory_NormRos_exists_gen_rosati
import Theorems.hex_49.hex_f2.Thm_GlobalTheory_ObjPull_pushEquiv_symm_left
import Theorems.hex_a7.hex_e7.Thm_GlobalTheory_T_exists_specialisation_with_thetaPoint
import Theorems.hex_89.hex_0a.Thm_GlobalTheory_T_exists_trait_specialisation_of_mem_closure_thetaPoints
import Theorems.hex_94.hex_c9.Thm_GlobalTheory_T_fullTorsionObject_existsUnique_moduliPoint
import Theorems.hex_27.hex_54.Thm_GlobalTheory_T_isProper_of_theta_unit_in_every_coset
import Theorems.hex_da.hex_e8.Thm_GlobalTheory_TateRoot_exists_tateIso_zeta_eq
import Theorems.hex_39.hex_f0.Thm_GlobalTheory_ThetaBaseChange_isThetaPt_pull
import Theorems.hex_56.hex_4b.Thm_GlobalTheory_ThetaPtUp_isThetaPt_iff
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.Ex.ThetaDescent
set_option maxHeartbeats 800000
theorem exists_full (hL : Laws) (hB : SecBaseChangeAnySt) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {D : Datum H} {l : Geo.Tor.Level H} {B F K κ : Type} [CommRing B] {bs : Base l B} [Field F] [Field K] [IsAlgClosed K]
    [CharZero K] [Field κ] {S : Scheme.{0}} (sF : S ⟶ Sp F) [LocallyOfFiniteType sF] (e : B →+* F) {sB : S ⟶ Sp B}
    (hs : sB = sF ≫ spMap e) (oF : Obj D l bs sB) (b : F →+* K) (i : K →+* κ) (y : Sp κ ⟶ S)
    (hy : y ≫ sF = spMap (i.comp b)) (o' : Full D κ) (φ : o'.P.A.left ⟶ oF.t.G.left)
    (cart : IsGrpPullback o'.P.A oF.t.G y φ) (lb : LBIso o'.P.L (oF.t.PP.L.pull φ))
    (hact : letI := H.starRing; ∀ x, (o'.oa.act x).left ≫ φ = φ ≫ (oF.t.act.act x).left)
    (m : ℕ) (hm : Odd m) (z : K) (v : D.La → K) (hz : (o'.I.ζ (m ^ 2) : κ) = i z) (hv : o'.Theta m fun x => i (v x)) :
    ∃ o : Full D K, o.ρ = b (e bs.ρ) ∧ (o.I.ζ (m ^ 2) : K) = z ∧ o.Theta m v := by
  letI := H.starRing
  have hG := hL.globalFns
  have hN : 0 < m ^ 2 := pow_pos hm.pos 2
  let P := objPolAV oF
  haveI := D.fin
  haveI := D.proj
  haveI : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
  haveI : Module.Flat ℤ D.La := Module.Flat.trans ℤ (𝓞 E) D.La
  haveI : Module.Free ℤ D.La := inferInstance
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian sF
  haveI : IsLocallyNoetherian (Sp K) := inferInstanceAs (IsLocallyNoetherian (Spec _))
  have hu : IsUnit (m : Γ(S, ⊤)) := by
    have := ((bs.unit m hm.pos).map (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom).map sB.appTop.hom
    rwa [map_natCast, map_natCast] at this
  let Φ := ObjPull.pushEquiv cart (baseOver (Sp κ))
  have p' : ∀ a, o'.I.ev (m ^ 2) a ^ m ^ 2 = 1 := fun a => (o'.I.onto _ hN _).2 ⟨a, rfl⟩
  have p'' : ∀ a, Φ (o'.I.ev (m ^ 2) a) ^ m ^ 2 = 1 := fun a => by rw [← map_pow, p', map_one]
  obtain ⟨A, _, _, j, s, k, t, J, xA, hj, hjk, hsk, hJ, ht, hx, hth⟩ := exists_spread hG hB sF P b i (𝟙 _ ≫ y)
    ((Category.assoc _ _ _).trans ((Category.id_comp _).trans hy)) m hm hu (fun a => Φ (o'.I.ev (m ^ 2) a))
    (fun a c => by rw [o'.I.add]; exact map_mul Φ _ _) p'' v
    ((ThetaPtUp.isThetaPt_iff (P₀ := P) cart lb (fun _ => rfl) p' _).1 hv)
  haveI : IsDominant (spMap j) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical j).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot j).1 hj]; exact bot_le)⟩
  haveI := oF.proper
  have inj : ∀ p q : Over.mk t ⟶ oF.t.G, J ≫ p = J ≫ q → p = q := fun p q h => Over.OverMorphism.ext
    (ext_of_isDominant_of_isSeparated (X := Sp A) oF.t.G.hom ((Over.w p).trans (Over.w q).symm) (spMap j)
      (hJ ▸ congrArg CommaMorphism.left h))
  have aadd : ∀ a c, xA (a + c) = xA a * xA c := fun a c => inj _ _ (by
    erw [MonObj.comp_mul, hx, hx, hx, o'.I.add]; exact map_mul Φ _ _)
  have apow : ∀ a, xA a ^ m ^ 2 = 1 := fun a => inj _ _ (by
    erw [MonObj.comp_pow, hx, MonObj.comp_one]; exact p'' a)
  have alin : ∀ (c : 𝓞 E) a, xA (c • a) = xA a ≫ oF.t.act.act c := fun c a => inj _ _ (by
    erw [← Category.assoc, hx, hx, o'.I.lin]
    apply Over.OverMorphism.ext
    show (_ ≫ (o'.oa.act c).left) ≫ φ = (_ ≫ φ) ≫ _
    rw [Category.assoc, hact, Category.assoc])
  have hzp : IsPrimitiveRoot z (m ^ 2) := IsPrimitiveRoot.of_map_of_injective (f := i)
    (hz ▸ IsPrimitiveRoot.coe_units_iff.2 (o'.I.ζ_prim _ hN)) i.injective
  obtain ⟨zu, rfl⟩ := hzp.isUnit hN.ne'
  have aweil : ∀ a c, WeilIs oF.t.G oF.t.PP.L (m ^ 2 : ℕ) (xA a) (xA c)
      (unitOn (Units.map k.toMonoidHom zu ^ D.EF a c)) := fun a c => by
    obtain ⟨w, hw, -⟩ := (hL.weil S P (m ^ 2) (Over.mk t)).1 _ _ (apow a) (apow c)
    have w₁ := CommPairing.weilIs_pull hG P.isAb P.isLB J hw
    rw [hx, hx] at w₁
    have w₂ := (weilIs_grpPullback_of_comm _ _ oF.t.G o'.P.A y φ _ _ oF.t.PP.isLB o'.P.isLB cart lb (baseOver _) _ _ _
      (Φ (o'.I.ev (m ^ 2) a)) (Φ (o'.I.ev (m ^ 2) c)) _ rfl rfl).1 (o'.I.isom _ hN a c)
    have w₃ := ((hL.weil S P (m ^ 2) _).1 _ _ (p'' a) (p'' c)).unique w₁ w₂
    have e₁ : o'.I.ζ (m ^ 2) = Units.map j.toMonoidHom (Units.map k.toMonoidHom zu) :=
      Units.ext (hz.trans (RingHom.congr_fun hjk _).symm)
    rw [e₁, ← map_zpow, hJ] at w₃
    have e₂ : w = unitOn (Units.map k.toMonoidHom zu ^ D.EF a c) :=
      Units.ext (appTop_injective hj ((congrArg Units.val w₃).trans (appTop_fnA j _).symm))
    exact e₂ ▸ hw
  have hsb : s.comp (k.comp b) = b := RingHom.ext fun c => hsk _
  obtain ⟨o, ⟨mp⟩⟩ := obj_pull E H D l B B bs bs (RingHom.id B) S _ sB (spMap (b.comp e)) (spMap s ≫ t) rfl rfl (by
    rw [hs, Category.assoc, ← Category.assoc t, ht, ← Category.assoc, ← spMap_comp, hsb, ← spMap_comp, ← spMap_comp,
      RingHom.comp_id]) oF
  have lb₁ : LBIso o.t.PP.L (oF.t.PP.L.pull mp.cm.F) := by
    obtain ⟨w, hw, -⟩ := mp.lin
    exact ⟨w, hw⟩
  obtain ⟨hdet, I, -⟩ := o.geom K (𝟙 _) (b.comp e) (Category.id_comp _)
  let Ψ := ObjPull.pushEquiv mp.cart (baseOver (Sp K))
  let J₀ : Over.mk (𝟙 _ ≫ spMap s ≫ t) ⟶ Over.mk t := Over.homMk (spMap s) (Category.id_comp _).symm
  let x₁ : D.La → (baseOver (Sp K) ⟶ o.t.G) := fun a => Ψ.symm (J₀ ≫ xA a)
  have hx₁ : ∀ a, (J₀ ≫ xA a).left = (x₁ a).left ≫ mp.cm.F := fun a =>
    (ObjPull.pushEquiv_symm_left mp.cart (baseOver (Sp K)) _).symm
  have p₁ : ∀ a, x₁ a ^ m ^ 2 = 1 := fun a => by
    refine (map_pow Ψ.symm _ _).symm.trans ?_
    erw [← MonObj.comp_pow, apow, MonObj.comp_one]
    exact map_one _
  obtain ⟨I₁, hI₁, hI₂⟩ := exists_tateIso_of_level l I hN
    (fun p q c c' hp hq h h' => by
      have := ((hL.weil _ (objPolAV o) (m ^ 2) _).1 _ _ hp hq).unique h h'
      exact Units.ext ((fnA_bijective K).1 (congrArg Units.val this)))
    zu (IsPrimitiveRoot.coe_units_iff.1 hzp) x₁
    (fun a c => by
      refine Eq.trans ?_ (map_mul Ψ.symm _ _)
      exact congrArg Ψ.symm ((congrArg (J₀ ≫ ·) (aadd a c)).trans (MonObj.comp_mul _ _ _)))
    (fun c a => Ψ.injective (Over.OverMorphism.ext (by
      change (x₁ _).left ≫ mp.cm.F = ((x₁ a).left ≫ (o.t.act.act c).left) ≫ mp.cm.F
      rw [Category.assoc, mp.act, ← Category.assoc, ← hx₁, ← hx₁, alin]
      rfl)))
    p₁
    (fun a c => by
      refine (weilIs_grpPullback_of_comm _ _ oF.t.G o.t.G _ mp.cm.F _ _ oF.t.PP.isLB o.t.PP.isLB mp.cart lb₁ (baseOver _)
        _ _ _ _ _ _ (hx₁ a) (hx₁ c)).2 ?_
      have w₁ := CommPairing.weilIs_pull hG P.isAb P.isLB J₀ (aweil a c)
      have e₁ : Units.map s.toMonoidHom (Units.map k.toMonoidHom zu ^ D.EF a c) = zu ^ D.EF a c := by
        rw [map_zpow]
        exact congrArg (· ^ _) (Units.ext (hsk _))
      exact (congrArg (WeilIs oF.t.G oF.t.PP.L _ _ _)
        (Units.ext ((appTop_fnA s _).trans (congrArg (fun q : Kˣ => fnA q.val) e₁)))).mp w₁)
  let oa : (objPolAV o).OAct (𝓞 E) :=
    { o.t.act.toRingAct with
      rosati := fun a _ => ⟨⊤, trivial, by
        obtain ⟨u, hu⟩ := GlobalTheory.NormRos.exists_gen_rosati o.t.PP.isLB _ _ (o.t.adj a)
        exact ⟨_, DVR.pullGen_isGen _ _ _ _ hu _⟩⟩ }
  refine ⟨⟨objPolAV o, oa, o.t.prim, b (e bs.ρ), by
    rw [← map_pow, ← map_pow, bs.ρ_sq, map_neg, map_neg, map_natCast, map_natCast], hdet, I₁, ‹_›⟩, rfl,
    congrArg Units.val hI₁, ?_⟩
  haveI : IsAffine (Over.mk t).left := inferInstanceAs (IsAffine (Spec _))
  haveI : IsAffine (Over.mk (𝟙 _ ≫ spMap s ≫ t)).left := inferInstanceAs (IsAffine (Spec _))
  have w₁ := ThetaBaseChange.isThetaPt_pull P hB J₀ hth
  have e₁ : I₁.ev (m ^ 2) = x₁ := funext hI₂
  have e₂ : (fun a => J₀.left.appTop.hom (fnA (k (v a)))) = fun a => fnOf (v a) := funext fun a =>
    (appTop_fnA s _).trans (congrArg fnA (hsk _))
  rw [e₂] at w₁
  change IsThetaPt (objPolAV o) m (I₁.ev (m ^ 2)) _
  rw [e₁]
  exact (ThetaPtUp.isThetaPt_iff (P₀ := P) (P := objPolAV o) mp.cart lb₁ hx₁ p₁ _).2 w₁
end GlobalTheory.Ex.ThetaDescent
end
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
namespace GlobalTheory.Ex.ThetaDescent
theorem exists_full_of_theta_in_subfield : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K κ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field κ] [IsAlgClosed κ] (i : K →+* κ) (m : ℕ) (ρ z : K) (v : D.La → K) (o' : Full D κ), Odd m → Compat H (m ^ 2) z ρ → o'.ρ = i ρ → (o'.I.ζ (m ^ 2) : κ) = i z → o'.Theta m (fun x => i (v x)) → ∃ o : Full D K, o.ρ = ρ ∧ (o.I.ζ (m ^ 2) : K) = z ∧ o.Theta m v := by
  intro hv h6 hU hX hT hE hA E _ _ _ H D l Xo c W₀ Y K κ _ _ _ _ _ i m ρ z v o' hm _ hρ hz hth
  haveI := c.fin
  have hr : H.rt0 ∈ c.F := c.le (baseKA l).ρ.2
  have hζ : zeta l.A ∈ c.F := c.le (baseKA l).ζ.2
  obtain ⟨b, hb⟩ := exists_embedding H c.F hr ρ (i.injective (by rw [map_pow, ← hρ, o'.ρ_sq, map_neg, map_natCast]))
  have hp : IsPrimitiveRoot (i (b ⟨_, hζ⟩)) l.A :=
    ((IsPrimitiveRoot.of_map_of_injective (f := c.F.val.toRingHom) (ζ := ⟨_, hζ⟩)
      (Complex.isPrimitiveRoot_exp l.A l.A_pos.ne') Subtype.val_injective).map_of_injective
        b.injective).map_of_injective i.injective
  obtain ⟨I, hI⟩ := GlobalTheory.TateRoot.exists_tateIso_zeta_eq E H D l κ _ _ _ o'.I l.A _ l.A_pos hp
  obtain ⟨y, ⟨hy, φ, h₁, h₂, h₃, -⟩, -⟩ := (GlobalTheory.T.fullTorsionObject_existsUnique_moduliPoint hv h6 hU hX hT hE hA E H D l Xo c W₀ Y κ (i.comp b)).1
    { o' with I := I } (fun r h => by
      obtain rfl : r = ⟨_, hr⟩ := Subtype.ext h
      exact hρ.trans (congrArg i hb.symm)) (fun r h => by
      obtain rfl : r = ⟨_, hζ⟩ := Subtype.ext h
      exact hI)
  haveI := Xo.smooth
  haveI : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim Xo.s
  obtain ⟨o, h₄, h₅⟩ := exists_full hv.1.1 hv.1.2.1.secBaseChangeAny (pullback.snd _ _)
    (IntermediateField.inclusion c.le).toRingHom pullback.condition Y.oF b i y hy o' φ h₁ h₂ h₃ m hm z v hz hth
  exact ⟨o, h₄.trans hb, h₅⟩
end GlobalTheory.Ex.ThetaDescent
end
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_fullObject_of_thetaPoint_in_algClosed_subfield : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K κ : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field κ] [IsAlgClosed κ] (i : K →+* κ) (m : ℕ) (ρ z : K) (v : D.La → K) (o' : Full D κ), Odd m → Compat H (m ^ 2) z ρ → o'.ρ = i ρ → (o'.I.ζ (m ^ 2) : κ) = i z → o'.Theta m (fun x => i (v x)) → ∃ o : Full D K, o.ρ = ρ ∧ (o.I.ζ (m ^ 2) : K) = z ∧ o.Theta m v := by
  first | exact @GlobalTheory.Ex.ThetaDescent.exists_full_of_theta_in_subfield | exact GlobalTheory.Ex.ThetaDescent.exists_full_of_theta_in_subfield | (intros; apply GlobalTheory.Ex.ThetaDescent.exists_full_of_theta_in_subfield <;> assumption)
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ClosurePoint
theorem solution :
    HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype), ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n j : ℕ) (ρ z : K) (v : D.La → K), n.Prime → Odd n → 2 ≤ j → Compat H ((n ^ j) ^ 2) z ρ → (∀ G, VanishC D (n ^ j) G → MvPolynomial.eval₂ (cf z ρ) v G = 0) → (∀ x, ∃ h, v (x + n ^ (j - 1) • h) ≠ 0) → ∃ o : Full D K, o.ρ = ρ ∧ (o.I.ζ ((n ^ j) ^ 2) : K) = z ∧ o.Theta (n ^ j) v := by
  intro h1 h2 h3 h4 h5 h6 h7 E _ _ _ H D l Xo c W₀ Y K _ _ _ n j ρ z v hn hodd hj hc hvan hcos
  have hm : Odd (n ^ j) := hodd.pow
  have hn3 : 3 ≤ n := by
    have := hn.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hm3 : 3 ≤ n ^ j := hn3.trans (Nat.le_self_pow (by omega) n)
  have hv0 : v ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := hcos 0
    exact hx (by rw [h]; rfl)
  obtain ⟨C, _, _, _, _, _, S, κ, _, _, res, i, o, M, v', r', z', hnorm, hS, hres, hth, hv', hr', hρ,
    hz', hz⟩ := GlobalTheory.T.exists_trait_specialisation_of_mem_closure_thetaPoints h1 h2 h3 h4 h5 h6 h7 E H D l Xo c W₀ Y K (n ^ j) ρ z v hm hc hv0 hvan
  have hunit : ∀ x, v x ≠ 0 → ‖(v' x : C)‖ = 1 := by
    intro x hx
    have hle : ‖(v' x : C)‖ ≤ 1 := (hS _).1 (v' x).2
    by_contra hne
    have h0 := hres (v' x) (lt_of_le_of_ne hle hne)
    rw [hv' x] at h0
    exact hx (i.injective (by rw [h0, map_zero]))
  have hprop : IsProper M.t.G.hom :=
    GlobalTheory.T.isProper_of_theta_unit_in_every_coset h1 h2 h3 h4 h5 h6 h7 E H D C o M n j hn hodd (hnorm n hn.pos) hj
      (fun x => v' x) hth (fun x => (hS _).1 (v' x).2)
      (fun x => (hcos x).imp fun h hh => hunit _ hh)
  obtain ⟨o', hρ', hζ', hth'⟩ := GlobalTheory.T.exists_specialisation_with_thetaPoint h1 h2 h3 h4 h5 h6 h7 E H D C hnorm o M hprop S hS κ res
    hres (n ^ j) v' hm hm3 hth (by
      obtain ⟨x, hx⟩ := hcos 0
      exact ⟨_, by rw [hv']; exact (map_ne_zero i).2 hx⟩)
  refine GlobalTheory.T.exists_fullObject_of_thetaPoint_in_algClosed_subfield h1 h2 h3 h4 h5 h6 h7 E H D l Xo c W₀ Y K κ i (n ^ j) ρ z v o' hm hc
    ((hρ' r' hr').trans hρ) ((hζ' _ (by positivity) z' hz').trans hz) ?_
  have : (fun x => res (v' x)) = fun x => i (v x) := funext hv'
  rwa [this] at hth'
