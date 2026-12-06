-- Prove2me | solution 1 for GlobalTheory.ThetaTraceBC.isThetaTrace_baseChange_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:29:27.902062+00:00
-- url     : https://prove2.me/submissions/d1a6516a-f54a-46af-b0c6-2d06fc230d35

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
import Theorems.hex_db.hex_1a.Thm_GlobalTheory_HeckeFrCompare_conj_apply
import Theorems.hex_78.hex_b0.Thm_GlobalTheory_HeckeFrCompare_over_iff
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_ThetaTrace_exists_isMulPull
import Theorems.hex_0f.hex_6b.Thm_GlobalTheory_ThetaTraceBC_conj_comp_eq_mulT
import Theorems.hex_e9.hex_03.Thm_GlobalTheory_ThetaTraceBC_isThetaTrace_iff_pull
import Theorems.hex_68.hex_ad.Thm_GlobalTheory_ThetaTraceBC_pow_eq_one_of_mem
import Theorems.hex_21.hex_f5.Thm_GlobalTheory_ThetaTraceBC_pullRel_of_frMap
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end
section
noncomputable section
namespace GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
section Swap
variable {Ω : Type} [CommRing Ω]
end Swap
end GlobalTheory.HeckeFrCompare
end
end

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.ThetaTraceBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {c : Coeff l} {K L : Type} [Field K] [Field L] [Algebra c.F K] [Algebra c.F L] {φ : K →ₐ[c.F] L}
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K L : Type) [Field K] [Field L] [Algebra c.F K] [Algebra c.F L] (φ : K →ₐ[c.F] L) (y z : FrPt Xo c K) (y' z' : FrPt Xo c L) (f : Fib Xo y.x ⟶ Fib Xo z.x) (f' : Fib Xo z.x ⟶ Fib Xo y.x) (g : Fib Xo y'.x ⟶ Fib Xo z'.x) (p : ℕ), 0 < p → FrMap φ y y' → FrMap φ z z' → IsPair (p ^ 2) f f' → IsBC φ.toRingHom f g → AllRat Xo y.x (p ^ 2) → (∃ β, IsRigIso Xo.univ.t.G Xo.univ.t.PP (conj y.x z.x f.left) ((p : ℤ) ^ 2) β) → (IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (conj y.x z.x f.left) p y.s z.s ↔ IsThetaTrace Xo.univ.t.G Xo.univ.t.PP (conj y'.x z'.x g.left) p y'.s z'.s) := by
  intro E _ _ _ H Dw l Xo c K L _ _ _ _ φ y z y' z' f f' g p _ hy hz hf hbc hrat hβ
  have : Flat (ptMap hy).left := by
    show Flat (spMap φ.toRingHom)
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField K) _
  have : Surjective (ptMap hy).left := ⟨fun q => ⟨(⊥ : PrimeSpectrum L), Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  have hΨ : conj y'.x z'.x g.left ≫ (ptMap hz ▷ Xo.univ.t.G).left =
      (ptMap hy ▷ Xo.univ.t.G).left ≫ conj y.x z.x f.left := by
    have a : ∀ {v : FrPt Xo c K} {v' : FrPt Xo c L} (h : FrMap φ v v'),
        ((swap v'.x).inv ≫ (ptMap h ▷ Xo.univ.t.G).left ≫ (swap v.x).hom) ≫ pullback.fst _ _ = pullback.fst _ _ :=
      fun h => by
        rw [Category.assoc, Category.assoc, swap_hom_fst, ← Over.comp_left, whiskerRight_snd, swap_inv_snd]
    have b : ∀ {v : FrPt Xo c K} {v' : FrPt Xo c L} (h : FrMap φ v v'),
        ((swap v'.x).inv ≫ (ptMap h ▷ Xo.univ.t.G).left ≫ (swap v.x).hom) ≫ pullback.snd _ _ =
          pullback.snd _ _ ≫ spMap φ.toRingHom := fun h => by
      rw [Category.assoc, Category.assoc, swap_hom_snd, ← Over.comp_left, whiskerRight_fst, Over.comp_left,
        swap_inv_fst_assoc]
      rfl
    have e := hbc.2.2 _ _ (a hy) (b hy) (a hz) (b hz)
    rw [conj_apply, conj_apply, ← cancel_mono (swap z.x).hom, ← cancel_epi (swap y'.x).inv]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using e
  refine isThetaTrace_iff_pull (A := Xo.univ.t.G) (L := Xo.univ.t.PP) abelianSchemeLaws_all.1.globalFns (UnivPol.pol Xo).isAb (σ := ptMap hy)
    (σ' := ptMap hz) rfl hΨ ((over_iff _).2 (Over.w g)) (fun c' hc' => ?_) (pullRel_of_frMap hy) (pullRel_of_frMap hz) hβ
    (exists_isMulPull p y.s)
  have hp := pow_eq_one_of_mem hΨ (conj_comp_eq_mulT hf.2.2.1) hc'
  let k : (Over.mk (spMap φ.toRingHom ≫ y.x) : Over Xo.X) ⟶ Over.mk y'.x := Over.homMk (𝟙 _) ((Category.id_comp _).trans hy.1)
  obtain ⟨a, ha⟩ := hrat L φ.toRingHom (k ≫ c') (by rw [← MonObj.comp_pow, hp, MonObj.comp_one])
  exact ⟨a, Over.OverMorphism.ext (ha.symm.trans (Category.id_comp _))⟩
