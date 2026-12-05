-- Prove2me | solution 1 for GlobalTheory.T.section_regular_on_model_of_nu_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:00:37.082495+00:00
-- url     : https://prove2.me/submissions/4defbb37-f3ce-41a7-a0c5-372f22c44147

import Mathlib
import Definitions.hex_fb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionRegularOnModelOfNuNonneg
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionRegularOnModelOfNuNonnegStatement
import Theorems.hex_5f.hex_c2.Thm_GlobalTheory_FieldBaseChange_sval_pullOver
import Theorems.hex_b5.hex_b3.Thm_GlobalTheory_NuRegular_exists_back
import Theorems.hex_45.hex_31.Thm_GlobalTheory_NuRegular_exists_extension
import Theorems.hex_86.hex_25.Thm_GlobalTheory_NuRegular_exists_forth
import Theorems.hex_86.hex_7d.Thm_GlobalTheory_NuRegular_exists_of_cast
import Theorems.hex_3f.hex_3c.Thm_GlobalTheory_NuRegular_isoCast_isGen
import Theorems.hex_ee.hex_b3.Thm_GlobalTheory_NuRegular_sval_isPullSec
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
namespace GlobalTheory.NuRegular
open GlobalTheory.FieldBaseChange
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k : ℕ) (F₀ : SecN Xo (xOf y) k) (hh : SecN Xo xF k), 1 ≤ k → IsPullSec Xo.univ.t.G Xo.univ.t.PP.L ((k : ℕ) : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₀ hh → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → ∃ σ, ReciprocityTheory.ChartRestriction.G.PullbackSections.SecTie I k F₀ σ := by
  intro E _ _ _ H Dw l Xo c T io y I P _ ϖ hϖ Q hQ F _ _ _ _ _ v hv xF h hl k F₀ hh hk hp hν
  letI := io.toAlgebra
  have c1 := I.m1.cart.1
  have c2 := I.m2.cart.1
  have hx : xF = spMap (algebraMap T.Fr F) ≫ y.1.x := by rw [← hl]; exact (Over.w h).symm
  let g : I.t'.G.left ⟶ (ptO Xo (xOf y) ⊗ Xo.univ.t.G).left := pullback.lift I.t'.G.hom I.m1.φ c1.w.symm
  have g1 : g ≫ (fst (ptO Xo (xOf y)) Xo.univ.t.G).left = I.t'.G.hom := pullback.lift_fst _ _ _
  have g2 : g ≫ (snd (ptO Xo (xOf y)) Xo.univ.t.G).left = I.m1.φ := pullback.lift_snd _ _ _
  obtain ⟨σt, hσt⟩ := exists_back Xo.univ.t.PP.isLB I.t'.PP.isLB I.rig1.1 k g g2 F₀
  let n : pullback I.G.G.hom (jK T.V) ⟶ I.t'.G.left :=
    c2.lift (pullback.fst _ _) (pullback.snd _ _) pullback.condition
  have n1 : n ≫ I.m2.φ = pullback.fst _ _ := c2.lift_fst _ _ _
  have n2 : n ≫ I.t'.G.hom = pullback.snd _ _ := c2.lift_snd _ _ _
  have hb : I.G.PP.L = P.U.LG.L := (congrArg RigLB.L P.bundle).symm
  obtain ⟨s, hs⟩ := exists_forth P.U.LG.isLB I.t'.PP.isLB (isoCast_isGen hb I.rig2.1) k n n1.symm σt
  have hg : ∀ {Z : Scheme.{0}} (r : Z ⟶ I.t'.G.left) (zp : Z ⟶ (ptO Xo (xOf y) ⊗ Xo.univ.t.G).left),
      zp ≫ (snd (ptO Xo (xOf y)) Xo.univ.t.G).left = r ≫ I.m1.φ →
      zp ≫ (fst (ptO Xo (xOf y)) Xo.univ.t.G).left = r ≫ I.t'.G.hom → zp = r ≫ g := fun r zp e₂ e₁ =>
    pullback.hom_ext (e₁.trans ((Category.assoc _ _ _).trans (congrArg _ g1)).symm)
      (e₂.trans ((Category.assoc _ _ _).trans (congrArg _ g2)).symm)
  have tie : SecTieF I P F xF k (extendSec P.U.toUnifPre F k s) hh := by
    refine ⟨hx, fun Z r zG zU e1 e2 e3 e4 z J₁ J₂ j' h₁ h₂ hj => ?_⟩
    let q := zG ≫ (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left
    have q1 : q ≫ pullback.fst I.G.G.hom (jK T.V) = r ≫ I.m2.φ := (Category.assoc _ _ _).trans e1
    have q2 : q ≫ pullback.snd I.G.G.hom (jK T.V) = r ≫ I.t'.G.hom := by
      refine Eq.trans ?_ e4
      rw [← Category.assoc zU, ← e3]
      refine (Category.assoc _ _ _).trans (Eq.trans (congrArg _ ?_) (Category.assoc _ _ _).symm)
      exact (Over.w (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).trans
        (Over.w (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).symm
    have qn : q ≫ n = r := c2.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg _ n1).trans q1)) ((Category.assoc _ _ _).trans ((congrArg _ n2).trans q2))
    have a₁ : sval (extendSec P.U.toUnifPre F k s) zG z J₂ = powVal s q z (J₂ (r ≫ I.m2.φ)) :=
      (sval_pullOver _ _ _ _ h₂).trans (congrArg (fun t => powVal s q z (J₂ t)) q1)
    have a₂ := hs Z q z (J₂ (r ≫ I.m2.φ)) j' (by rw [qn]; exact h₂ (r ≫ I.m2.φ)) (by rw [qn]; exact hj)
    rw [qn] at a₂
    have u : zU ≫ (h ▷ Xo.univ.t.G).left = r ≫ g := by
      refine hg r _ ?_ ?_
      · rw [Category.assoc, ← Over.comp_left, whiskerRight_snd, e2]
      · rw [Category.assoc, ← Over.comp_left, whiskerRight_fst, Over.comp_left, hl, e4]
    have b₁ : sval hh zU z J₁ = powVal F₀ (r ≫ g) z (J₁ (r ≫ I.m1.φ)) := by
      refine (congrArg (fun t => powVal hh zU z (J₁ t)) e2).trans ((sval_isPullSec hp zU z _ ?_).trans (by rw [u]))
      rw [← e2]
      exact h₁ _
    have b₂ := hσt Z r z (J₁ (r ≫ I.m1.φ)) j' (h₁ (r ≫ I.m1.φ)) hj
    refine (congrArg (· * _) (a₁.trans a₂)).trans (Eq.trans ?_ (congrArg (· * _) (b₁.trans b₂)).symm)
    ring
  obtain ⟨σ₀, h₀⟩ := exists_extension hϖ hv hQ P.U hk s fun t ht => hν _ t tie ht
  let u : I.t'.G.left ⟶ pullback I.G.G.hom (jK T.V) := pullback.lift I.m2.φ I.t'.G.hom c2.w
  have u1 : u ≫ pullback.fst _ _ = I.m2.φ := pullback.lift_fst _ _ _
  have u2 : u ≫ pullback.snd _ _ = I.t'.G.hom := pullback.lift_snd _ _ _
  have un : u ≫ n = 𝟙 _ := c2.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg _ n1).trans (u1.trans (Category.id_comp _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg _ n2).trans (u2.trans (Category.id_comp _).symm)))
  obtain ⟨σ, hσ⟩ := exists_of_cast hb I.w2 k σt σ₀ fun Z r z J J' hJ hJ' => by
    have r1 : (r ≫ u) ≫ pullback.fst I.G.G.hom (jK T.V) = r ≫ I.m2.φ := by rw [Category.assoc, u1]
    have rn : (r ≫ u) ≫ n = r := by rw [Category.assoc, un, Category.comp_id]
    have a₁ := SectionScalarValuation.secScal_sval h₀ (r ≫ u) z hJ
    have a₂ := hs Z (r ≫ u) z (J (r ≫ I.m2.φ)) (J' (r ≫ 𝟙 _)) (by rw [rn]; exact hJ (r ≫ I.m2.φ))
      (by rw [rn]; exact hJ' (r ≫ 𝟙 _))
    rw [rn] at a₂
    rw [r1] at a₁
    exact a₁.trans ((congrArg (fun t => powVal s (r ≫ u) z (J t)) r1).trans a₂)
  refine ⟨σ, σt, fun Z r zp e₂ e₁ z J J' hJ hJ' => ?_, hσ⟩
  obtain rfl := hg r zp e₂ e₁
  exact (congrArg (fun t => powVal F₀ (r ≫ g) z (J t)) e₂).trans
    (hσt Z r z (J (r ≫ I.m1.φ)) (J' (r ≫ 𝟙 _)) (hJ (r ≫ I.m1.φ)) (hJ' (r ≫ 𝟙 _)))
end GlobalTheory.NuRegular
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k : ℕ) (F₀ : SecN Xo (xOf y) k) (hh : SecN Xo xF k), 1 ≤ k → IsPullSec Xo.univ.t.G Xo.univ.t.PP.L ((k : ℕ) : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₀ hh → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → ∃ σ, ReciprocityTheory.ChartRestriction.G.PullbackSections.SecTie I k F₀ σ := by
  first | exact @GlobalTheory.NuRegular.main | exact GlobalTheory.NuRegular.main | (intros; apply GlobalTheory.NuRegular.main <;> assumption)
