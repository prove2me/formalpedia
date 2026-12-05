-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SabModel.obj_of_sections
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:56:52.903786+00:00
-- url     : https://prove2.me/submissions/b2cd6475-eca4-42d2-bb02-38e0471a34e6

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniquePoint
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_82.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObject
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj
import Definitions.hex_c1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPrincipalDim
import Definitions.hex_bf.hex_aa.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelObjectSections
import Definitions.hex_38.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalLieMultiplicityType
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_17.hex_36.Thm_GlobalTheory_FullPoint_exists_eq_nsmul
import Theorems.hex_33.hex_5e.Thm_GlobalTheory_FullPoint_exists_tateIso_up
import Theorems.hex_66.hex_05.Thm_GlobalTheory_FullPoint_spMap_inj
import Theorems.hex_78.hex_32.Thm_GlobalTheory_TorsionFieldExt_comp_injective
import Theorems.hex_0f.hex_fd.Thm_GlobalTheory_TorsionFieldExt_exists_of_isAlgClosed
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
import Theorems.hex_f7.hex_23.Thm_PositivityTheory_Xgn_ModelSectionsTransport_exists_common
import Theorems.hex_f7.hex_95.Thm_PositivityTheory_Xgn_TateIsomorphismDescent_exists_root
import Theorems.hex_98.hex_a2.Thm_PositivityTheory_Xgn_TateIsomorphismDescent_exists_weilIs
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
theorem PositivityTheory.Xgn.tate_isomorphism_descends : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (S : Scheme.{0}) (P : Out.PolAV S) (act : 𝓞 E → (P.A ⟶ P.A)), (∀ c, IsMonHom (act c)) → ∀ (K Ω : Type) [Field K] [Field Ω] [IsAlgClosed K] [IsAlgClosed Ω] [CharZero K] (i : K →+* Ω) (x : Sp K ⟶ S) (x' : Sp Ω ⟶ S) (u : Over.mk x' ⟶ Over.mk x), u.left = spMap i → ∀ I' : TateIso D Ω (Over.mk x' ⟶ P.A) (fun c y => y ≫ act c) (fun n y y' c => Out.WeilIs P.A P.L n y y' (unitOn c)), ∃ I : TateIso D K (Over.mk x ⟶ P.A) (fun c y => y ≫ act c) (fun n y y' c => Out.WeilIs P.A P.L n y y' (unitOn c)), ∀ n v, 0 < n → I'.ev n v = u ≫ I.ev n v := by
  intro E _ _ _ H D S P act hact K Ω _ _ _ _ _ i x x' u hu I'
  have laws := GlobalTheory.abelianSchemeLaws_all.1
  have : CharZero Ω := (RingHom.charZero_iff i.injective).1 ‹_›
  let f : (Over.mk x ⟶ P.A) →* (Over.mk x' ⟶ P.A) := MonoidHom.mk' (u ≫ ·) (MonObj.comp_mul u)
  have hinj : Function.Injective f := GlobalTheory.TorsionFieldExt.comp_injective u P.A
  have ginj : Function.Injective (Units.map i.toMonoidHom : Kˣ →* Ωˣ) := Units.map_injective i.injective
  have hu' : ∀ c : Kˣ, unitOn (Units.map i.toMonoidHom c) = Units.map u.left.appTop.hom.toMonoidHom (unitOn c) :=
    fun c => by
      rw [hu]
      exact Units.ext (congrArg (fun q => q.hom c.val) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom i)))
  have hev : ∀ (n : ℕ) (v : D.La), ∃ y : Over.mk x ⟶ P.A, (n = 0 → y = 1) ∧ (0 < n → f y = I'.ev n v) := by
    intro n v
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, fun _ => rfl, fun h => absurd h (lt_irrefl 0)⟩
    · obtain ⟨y, -, hy⟩ := GlobalTheory.TorsionFieldExt.exists_of_isAlgClosed laws P u (Nat.cast_ne_zero.2 hn.ne')
        (Nat.cast_ne_zero.2 hn.ne') (I'.ev n v) ((I'.onto n hn _).2 ⟨v, rfl⟩)
      exact ⟨y, fun h => absurd h hn.ne', fun _ => hy⟩
  choose ev ev0 evp using hev
  have hζ : ∀ n : ℕ, ∃ w : Kˣ, 0 < n → Units.map i.toMonoidHom w = I'.ζ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, fun h => absurd h (lt_irrefl 0)⟩
    · obtain ⟨w, hw⟩ := PositivityTheory.Xgn.TateIsomorphismDescent.exists_root i hn (I'.ζ n) (I'.ζ_prim n hn).pow_eq_one
      exact ⟨w, fun _ => hw⟩
  choose ζ hζ using hζ
  have tors : ∀ n, 0 < n → ∀ a, ev n a ^ n = 1 := fun n hn a => hinj (by
    rw [map_pow, evp n a hn, map_one]; exact (I'.onto n hn _).2 ⟨a, rfl⟩)
  refine ⟨{ ζ := ζ
            ζ_prim := fun n hn => IsPrimitiveRoot.of_map_of_injective (f := (Units.map i.toMonoidHom : Kˣ →* Ωˣ))
              (by rw [hζ n hn]; exact I'.ζ_prim n hn) ginj
            ζ_pow := fun n m hn hm => ginj (by
              rw [map_pow, hζ _ (Nat.mul_pos hn hm), hζ n hn, I'.ζ_pow n m hn hm])
            ev := ev
            add := fun n a b => ?_
            lin := fun n c a => ?_
            ker := fun n hn a => by rw [← I'.ker n hn a, ← evp n a hn, map_eq_one_iff f hinj]
            onto := fun n hn z => ⟨fun hz => ?_, ?_⟩
            tower := fun n m hn hm a => hinj (by
              rw [map_pow, evp _ a (Nat.mul_pos hn hm), evp n a hn, I'.tower n m hn hm])
            isom := fun n hn a b => ?_ }, fun n v hn => (evp n v hn).symm⟩
  · rcases Nat.eq_zero_or_pos n with h | hn
    · rw [ev0 n _ h, ev0 n _ h, ev0 n _ h, _root_.mul_one]
    · exact hinj (by rw [map_mul, evp n _ hn, evp n _ hn, evp n _ hn, I'.add])
  · rcases Nat.eq_zero_or_pos n with h | hn
    · have := hact c
      rw [ev0 n _ h, ev0 n _ h]
      exact (MonObj.one_comp (act c)).symm
    · refine hinj ?_
      rw [evp n _ hn, I'.lin, ← evp n a hn]
      exact Category.assoc u (ev n a) (act c)
  · obtain ⟨a, ha⟩ := (I'.onto n hn (f z)).1 (by rw [← map_pow, hz, map_one])
    exact ⟨a, hinj ((evp n a hn).trans ha)⟩
  · rintro ⟨a, rfl⟩
    exact tors n hn a
  · obtain ⟨c, hc⟩ := PositivityTheory.Xgn.TateIsomorphismDescent.exists_weilIs S P n _ _ _ (tors n hn a) (tors n hn b)
    obtain ⟨w, rfl⟩ : ∃ w : Kˣ, unitOn w = c :=
      ⟨Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom c,
        Units.ext (CommRingCat.inv_hom_apply (Scheme.ΓSpecIso (CommRingCat.of K)) c.val)⟩
    have h₁ := GlobalTheory.CommPairing.weilIs_pull laws.globalFns P.isAb P.isLB u hc
    rw [← hu'] at h₁
    have h₂ := I'.isom n hn a b
    rw [← evp n a hn, ← evp n b hn, ← hζ n hn, ← map_zpow] at h₂
    have e := ginj (GlobalTheory.weilIs_unique_fieldPoint S P.A P.L P.isLB Ω x' n _ _ _ _ h₁ h₂)
    rw [← e]
    exact hc
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace PositivityTheory.Xgn.ModelSectionsTransport
theorem exists_transport {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
    {F K L : Type} [Field F] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [CharZero F]
    (t : SAB H (Sp F)) (ht : IsPrincipal t) (g : F →+* K) (h : F →+* L)
    (I : TateIso D L (Over.mk (spMap h) ⟶ t.G) (fun a g => g ≫ t.act.act a)
      (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c))) :
    ∃ J : TateIso D K (Over.mk (spMap g) ⟶ t.G) (fun a g => g ≫ t.act.act a)
      (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c)),
      ∀ n, 0 < n → ∀ v (s : 𝟙_ (Over (Sp F)) ⟶ t.G), toUnit _ ≫ s = I.ev n v → toUnit _ ≫ s = J.ev n v := by
  obtain ⟨Ω, _, _, i, j, hij⟩ := exists_common g h
  haveI : CharZero K := charZero_of_injective_ringHom g.injective
  haveI : CharZero L := charZero_of_injective_ringHom h.injective
  let uK : Over.mk (spMap (i.comp g)) ⟶ Over.mk (spMap g) :=
    Over.homMk (spMap i) (spMap_comp g i).symm
  let uL : Over.mk (spMap (i.comp g)) ⟶ Over.mk (spMap h) :=
    Over.homMk (spMap j) (by rw [hij, spMap_comp]; rfl)
  obtain ⟨I', -, hI'⟩ := GlobalTheory.FullPoint.exists_tateIso_up (D := D)
    GlobalTheory.abelianSchemeLaws_all.1 (SabModel.pol t ht) t.act.act j uL rfl I
  obtain ⟨J, hJ⟩ := PositivityTheory.Xgn.tate_isomorphism_descends E H D (Sp F) (SabModel.pol t ht)
    t.act.act t.act.hom K Ω i _ _ uK rfl I'
  refine ⟨J, fun n hn v s hs => ?_⟩
  apply GlobalTheory.TorsionFieldExt.comp_injective uK t.G
  show uK ≫ (toUnit _ ≫ s) = uK ≫ J.ev n v
  rw [← hJ n v hn, hI' n v, ← hs, ← Category.assoc,
    toUnit_unique (uK ≫ toUnit _) (uL ≫ toUnit _), Category.assoc]
  rfl
end PositivityTheory.Xgn.ModelSectionsTransport
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
theorem PositivityTheory.Xgn.model_object_sections : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (F : IntermediateField ℚ ℂ) (hK : KA l ≤ F) (t : SAB H (Sp F)), IsPrincipal t → l.A = 1 → (∀ (k : Type) [Field k] [IsAlgClosed k] (g : F →+* k) (τ : 𝓞 E →+* k), (τ H.rt = g (IntermediateField.inclusion hK (baseKA l).ρ) → LieMult t.act (spMap g) τ D.p) ∧ (τ H.rt ≠ g (IntermediateField.inclusion hK (baseKA l).ρ) → LieMult t.act (spMap g) τ D.q)) → ∀ I : TateIso D ℂ (Over.mk (spMap (algebraMap F ℂ)) ⟶ t.G) (fun a g => g ≫ t.act.act a) (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c)), (∀ a : D.La, ∃ s : 𝟙_ (Over (Sp F)) ⟶ t.G, toUnit _ ≫ s = I.ev l.M a) → ∃ o : Obj D l (baseKA l) (spMap (IntermediateField.inclusion hK).toRingHom), o.t = t := by
  intro E _ _ _ H D l F hK t ht hA hLie I hsec
  obtain ⟨hpr, ham, hkt⟩ := id ht
  have hM : 0 < l.M := by have := l.three_le; omega
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp l.coprime)
  choose eta heta using fun a => hsec (e' • a)
  have inj := GlobalTheory.TorsionFieldExt.comp_injective (x := 𝟙 (Sp F))
    (toUnit (Over.mk (spMap (algebraMap F ℂ)))) t.G
  refine ⟨⟨t, hpr, ham, hkt, eta, fun a c => inj ?_, fun a ha => inj ?_, fun _ => 1,
    fun _ _ => (mul_one 1).symm, fun _ => rfl, ?_⟩, rfl⟩
  · show toUnit _ ≫ eta (a + c) = toUnit _ ≫ (eta a * eta c)
    rw [comp_mul, heta, heta, heta, smul_add, I.add]
  · show toUnit _ ≫ eta a = toUnit _ ≫ 1
    rw [MonObj.comp_one, heta]
    obtain ⟨c, hc⟩ := GlobalTheory.FullPoint.exists_eq_nsmul (D := D) l ((mul_comm _ _).trans l.prod) he' ha
    exact (I.ker _ hM _).mpr ⟨c, hc⟩
  intro k _ _ x β hx
  obtain ⟨g, rfl⟩ : ∃ g : F →+* k, x = spMap g :=
    ⟨(Spec.preimage x).hom, by simp [spMap, Spec.map_preimage]⟩
  have hβ : β = g.comp (IntermediateField.inclusion hK).toRingHom :=
    GlobalTheory.FullPoint.spMap_inj (by rw [spMap_comp]; exact hx.symm)
  subst hβ
  obtain ⟨J, hJ⟩ := PositivityTheory.Xgn.ModelSectionsTransport.exists_transport D t ht g (algebraMap F ℂ) I
  refine ⟨fun τ => hLie k g τ, J, ?_, fun a => ?_, fun a ha => ?_⟩
  · have a1 : J.ζ l.A = 1 := by
      have h := J.ζ_prim l.A l.A_pos
      rw [hA] at h ⊢
      exact IsPrimitiveRoot.one_right_iff.mp h
    have b1 : (baseKA l).ζ = 1 := by
      have h := (baseKA l).ζ_prim
      rw [hA] at h
      exact IsPrimitiveRoot.one_right_iff.mp h
    rw [a1, b1, map_one, Units.val_one]
  · simp only [MonObj.comp_one]
    symm
    rw [hA]
    exact (J.ker 1 one_pos a).mpr ⟨a, (one_smul ℕ a).symm⟩
  · rw [hJ l.M hM (e' • a) (eta a) (heta a)]
    obtain ⟨c, hc⟩ := GlobalTheory.FullPoint.exists_eq_nsmul (D := D) l l.prod he ha
    have h0 : J.ev l.M (e • a) = 1 := (J.ker _ hM _).mpr ⟨c, hc⟩
    calc J.ev l.M (e' • a) = J.ev l.M (e • a) * J.ev l.M (e' • a) := by rw [h0, _root_.one_mul]
      _ = J.ev l.M a := by rw [← J.add, ← add_smul, hee, one_smul]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SabModel
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (F : IntermediateField ℚ ℂ) (hK : KA l ≤ F) (t : SAB H (Sp F)), IsPrincipal t → l.A = 1 → (∀ (k : Type) [Field k] [IsAlgClosed k] (g : F →+* k) (τ : 𝓞 E →+* k), (τ H.rt = g (IntermediateField.inclusion hK (baseKA l).ρ) → LieMult t.act (spMap g) τ D.p) ∧ (τ H.rt ≠ g (IntermediateField.inclusion hK (baseKA l).ρ) → LieMult t.act (spMap g) τ D.q)) → ∀ I : TateIso D ℂ (Over.mk (spMap (algebraMap F ℂ)) ⟶ t.G) (fun a g => g ≫ t.act.act a) (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c)), (∀ a : D.La, ∃ s : 𝟙_ (Over (Sp F)) ⟶ t.G, toUnit _ ≫ s = I.ev l.M a) → ∃ o : Obj D l (baseKA l) (spMap (IntermediateField.inclusion hK).toRingHom), o.t = t := by
  exact @PositivityTheory.Xgn.model_object_sections
