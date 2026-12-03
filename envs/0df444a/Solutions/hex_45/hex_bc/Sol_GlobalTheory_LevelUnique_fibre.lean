-- Prove2me | solution 1 for GlobalTheory.LevelUnique.fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:50:50.817351+00:00
-- url     : https://prove2.me/submissions/28ea3714-27ef-4369-9605-b4e652d4b972

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_LevelUnique_core
import Theorems.hex_1e.hex_c5.Thm_GlobalTheory_LevelUnique_move
import Theorems.hex_da.hex_6f.Thm_GlobalTheory_LevelUnique_toStk_sval
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_ThetaScalar_eq_zero_of_sval
import Theorems.hex_0a.hex_c7.Thm_GlobalTheory_ThetaScalar_sval_eq_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.LevelUnique
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits GlobalTheory.ThetaScalar
namespace GlobalTheory.LevelUnique
theorem _root_.solution (hL : Laws) {S : Scheme.{0}} (P : PolAV S) {F : Type} [Field F] [IsAlgClosed F] [CharZero F]
    (y : Sp F ⟶ S) {V : Type} (x : V → (Over.mk y ⟶ P.A)) (k : ℕ) (p p' : Over.mk y ⟶ P.A) (good : V → Prop)
    (s₀ : ArcPts.SecP P.L (pullback.fst P.A.hom y) k) (hk : 1 ≤ k) (hp : p ^ k = 1) (hp' : p' ^ k = 1)
    (dense : ∀ m, 1 ≤ m → ∀ u : ArcPts.SecP P.L (pullback.fst P.A.hom y) m,
      (∀ v j, ⊤ ≤ (x v).left ⁻¹ᵁ P.L.U j → ArcPts.sval u (ArcPts.fib (x v)) j = 0) → ∀ i, u.f i = 0)
    (hs : ∃ i, s₀.f i ≠ 0)
    (hgood : ∀ v j, ⊤ ≤ (x v).left ⁻¹ᵁ P.L.U j → ArcPts.sval s₀ (ArcPts.fib (x v)) j ≠ 0 → good v)
    (ratio : ∀ v, good v → ∀ (t₁ t₂ : ArcPts.SecP P.L (pullback.fst P.A.hom y) k) j j',
      ⊤ ≤ (x v * p).left ⁻¹ᵁ P.L.U j → ⊤ ≤ (x v * p').left ⁻¹ᵁ P.L.U j' →
      ArcPts.sval t₁ (ArcPts.fib (x v * p)) j * ArcPts.sval t₂ (ArcPts.fib (x v * p')) j' =
        ArcPts.sval t₂ (ArcPts.fib (x v * p)) j * ArcPts.sval t₁ (ArcPts.fib (x v * p')) j') : p = p' := by
  obtain ⟨P', g, hg, -, hmul, t, ht⟩ := hL.polBaseChange S (Spec (CommRingCat.of F)) y P
  obtain ⟨w, hw⟩ : LBIso P'.L (P.L.pull g) := LBIso.symm ⟨t, ht⟩
  let T := baseOver (Spec (CommRingCat.of F))
  let σ : P'.A ⟶ T ⊗ P'.A := lift (Over.homMk P'.A.hom (Category.comp_id _)) (𝟙 _)
  have h₁ : σ ≫ snd _ _ = 𝟙 _ := lift_snd _ _
  have h₂ : snd _ _ ≫ σ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact Over.mkIdTerminal.hom_ext _ _
    · rw [Category.assoc, h₁, Category.comp_id, Category.id_comp]
  have h₁' : σ.left ≫ (snd T P'.A).left = 𝟙 _ := congrArg CommaMorphism.left h₁
  have h₂' : (snd T P'.A).left ≫ σ.left = 𝟙 _ := congrArg CommaMorphism.left h₂
  have hh : ((snd T P'.A).left ≫ hg.isoPullback.hom) ≫ (hg.isoPullback.inv ≫ σ.left) = 𝟙 _ := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, h₂']
  have hh' : (hg.isoPullback.inv ≫ σ.left) ≫ ((snd T P'.A).left ≫ hg.isoPullback.hom) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc σ.left, h₁', Category.id_comp, Iso.inv_hom_id]
  have mv := move P.isLB P'.isLB w hw (snd T P'.A).left (pullback.fst P.A.hom y) _ _
    (by rw [Category.assoc, hg.isoPullback_hom_fst]) hh hh'
  let φ₀ : (Over.mk y ⟶ P.A) → (T ⟶ P'.A) := fun a =>
    Over.homMk (hg.lift a.left (𝟙 _) ((Over.w a).trans (Category.id_comp _).symm)) (hg.lift_snd _ _ _)
  have φg : ∀ a, (φ₀ a).left ≫ g = a.left := fun a => hg.lift_fst _ _ _
  have inj : ∀ a b : T ⟶ P'.A, a.left ≫ g = b.left ≫ g → a = b := fun a b e =>
    Over.OverMorphism.ext (hg.hom_ext e ((Over.w a).trans (Over.w b).symm))
  let io : Over.mk (T.hom ≫ y) ⟶ Over.mk y := Over.homMk (𝟙 _) rfl
  have tb : ∀ a, toBase hg.w (φ₀ a) = io ≫ a := fun a =>
    Over.OverMorphism.ext ((φg a).trans (Category.id_comp _).symm)
  let φ : (Over.mk y ⟶ P.A) →* (T ⟶ P'.A) := MonoidHom.mk' φ₀ fun a b => inj _ _ (by
    have e := hmul T (φ₀ a) (φ₀ b)
    rw [tb, tb, ← MonObj.comp_mul] at e
    exact (φg _).trans ((Category.id_comp _).symm.trans (congrArg CommaMorphism.left e).symm))
  have pt : ∀ a, (ptSecT P'.A (φ a)).left ≫ (snd T P'.A).left ≫ hg.isoPullback.hom = ArcPts.fib a := fun a => by
    have e : (ptSecT P'.A (φ a)).left ≫ (snd T P'.A).left = (φ₀ a).left :=
      congrArg CommaMorphism.left (lift_snd (𝟙 _) (φ a))
    rw [← Category.assoc, e]
    apply pullback.hom_ext
    · rw [Category.assoc, hg.isoPullback_hom_fst, φg]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, hg.isoPullback_hom_snd]
      exact (hg.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have fq : ∀ a : Over.mk y ⟶ P.A, ArcPts.fib a ≫ pullback.fst P.A.hom y = a.left := fun a => pullback.lift_fst _ _ _
  let z : Sp F := IsLocalRing.closedPoint F
  obtain ⟨J, hJ⟩ := ConstFam.exists_good' P.isLB z
  obtain ⟨J', hJ'⟩ := ConstFam.exists_good' P'.isLB z
  have ch : ∀ a : Over.mk y ⟶ P.A, ⊤ ≤ a.left ⁻¹ᵁ P.L.U (J a.left) := fun a =>
    (top_le_iff_mem (F := F) a.left _ z).2 (hJ a.left)
  have rd : ∀ (m : ℕ) (a : Over.mk y ⟶ P.A) j, ⊤ ≤ a.left ⁻¹ᵁ P.L.U j → ∃ c : ((Sp F).presheaf.stalk z)ˣ,
      ∀ (u : ArcPts.SecP P.L (pullback.fst P.A.hom y) m) (u' : LB.Sec (LPow P'.A P'.L m T)),
        (∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ P'.A).left) (z : Z) J J', Good P.L z J → Good P'.L z J' →
          sval u (r ≫ (snd T P'.A).left ≫ hg.isoPullback.hom) z J =
            (ConstFam.wVal w z J J' (r ≫ (snd T P'.A).left) ^ (m : ℤ)).val * secVal u' r z J') →
        toStk z (ArcPts.sval u (ArcPts.fib a) j) = c.val * secVal (Z := Sp F) u' (ptSecT P'.A (φ a)).left z J' :=
    fun m a j hj => ⟨_ * _, fun u u' H => by
      have e := H (Sp F) (ptSecT P'.A (φ a)).left z J J' hJ hJ'
      refine (toStk_sval u _ z hJ j (by rw [fq]; exact hj)).trans ?_
      rw [Units.val_mul, _root_.mul_assoc]
      exact congrArg _ ((congrArg (fun r => sval u r z J) (pt a)).symm.trans e)⟩
  obtain ⟨s₁, hs₁⟩ := (mv k).1 s₀
  have main : φ p = φ p' := by
    refine core hL P' z J' hJ' (fun v => φ (x v)) k (φ p) (φ p') good s₁ hk (by rw [← map_pow, hp, map_one])
      (by rw [← map_pow, hp', map_one]) (fun m hm u' hu' => ?_) ?_ (fun v hv => ?_) fun v hv t₁ t₂ => ?_
    · obtain ⟨u, hu⟩ := (mv m).2 u'
      have h0 := dense m hm u fun v j hj => by
        obtain ⟨c, hc⟩ := rd m (x v) j hj
        refine (toStk z).injective ((hc u u' hu).trans ?_)
        rw [hu' v, MulZeroClass.mul_zero, map_zero]
      refine eq_zero_of_sval (K := Fin 1) (φ := fun _ => (snd T P'.A).left) (ε := fun _ => (m : ℤ)) P'.isLB u'
        fun b I' hI' => ?_
      obtain ⟨I, hI⟩ := ConstFam.exists_good' P.isLB b
      exact (Units.mul_right_eq_zero _).1 ((hu _ _ b I I' hI hI').symm.trans (sval_eq_zero u h0 _ b hI))
    · by_contra hn
      push Not at hn
      obtain ⟨i, hi⟩ := hs
      refine hi (eq_zero_of_sval P.isLB s₀ (fun b I hI => ?_) i)
      obtain ⟨I', hI'⟩ := ConstFam.exists_good' P'.isLB b
      have e := hs₁ _ (hg.isoPullback.inv ≫ σ.left) b I I' hI hI'
      rw [hh', sval_eq_zero s₁ hn _ b hI', MulZeroClass.mul_zero] at e
      exact e
    · obtain ⟨c, hc⟩ := rd k (x v) _ (ch _)
      refine hgood v _ (ch _) fun e => hv ?_
      have e' := hc s₀ s₁ hs₁
      rw [e, map_zero] at e'
      exact (Units.mul_right_eq_zero _).1 e'.symm
    · obtain ⟨u₁, h₁⟩ := (mv k).2 t₁
      obtain ⟨u₂, h₂⟩ := (mv k).2 t₂
      obtain ⟨c, hc⟩ := rd k (x v * p) _ (ch _)
      obtain ⟨c', hc'⟩ := rd k (x v * p') _ (ch _)
      have H := congrArg (toStk z) (ratio v hv u₁ u₂ _ _ (ch _) (ch _))
      rw [map_mul, map_mul, hc u₁ t₁ h₁, hc u₂ t₂ h₂, hc' u₁ t₁ h₁, hc' u₂ t₂ h₂, _root_.mul_mul_mul_comm,
        _root_.mul_mul_mul_comm c.val (secVal t₂ _ z J'), ← Units.val_mul, Units.mul_right_inj, map_mul, map_mul] at H
      exact H
  exact Over.OverMorphism.ext ((φg p).symm.trans ((congrArg (fun a => a.left ≫ g) main).trans (φg p')))
end GlobalTheory.LevelUnique
