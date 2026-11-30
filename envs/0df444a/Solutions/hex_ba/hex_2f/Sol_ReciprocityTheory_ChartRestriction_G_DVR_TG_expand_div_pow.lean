-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.TG.expand_div_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:12:30.121681+00:00
-- url     : https://prove2.me/submissions/be94aa00-15fb-45d0-988b-6c9e7a3df6bc

import Definitions.hex_1d.hex_2d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenLevel
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_89.hex_97.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenDiv
import Theorems.hex_25.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_expand_div_one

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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace ReciprocityTheory.ChartRestriction.G.DVR.TG
theorem _root_.solution (U : UnifPre I D A G) (hWI : WeightIndepSt) {ϖ : R} (hϖ : ϖ ≠ 0)
    (hI : I = Ideal.span {ϖ}) (n : ℕ) : ∀ (σ τ : H0 U.LG.L 1), (∀ j, σ.f j = toW G.hom _ (ϖ ^ n) * τ.f j) →
    ∀ (f : ∀ α, D.toPre.SecB 1 α), (∀ e, U.ExpandsAt e 1 σ f) →
    ∃ g : ∀ α, D.toPre.SecB 1 α, (∀ α j, (f α).f j = toW D.toPre.P.A.hom _ (ϖ ^ n) * (g α).f j) ∧
      ∀ e, U.ExpandsAt e 1 τ g := by
  induction n with
  | zero =>
    intro σ τ hστ f hf
    refine ⟨f, fun α j => by rw [pow_zero, map_one, _root_.one_mul], fun e => ?_⟩
    have : σ = τ := SecOps.sec_ext fun j => by rw [hστ, pow_zero, map_one, _root_.one_mul]
    rw [← this]; exact hf e
  | succ n ih =>
    intro σ τ hστ f hf
    let σ' : H0 U.LG.L 1 := SecOps.secScale (scal G.hom (ϖ ^ n)) τ
    have h1 : ∀ j, σ.f j = toW G.hom _ ϖ * σ'.f j := fun j => by
      rw [hστ]
      show _ = _ * (toW G.hom _ (ϖ ^ n) * τ.f j)
      rw [pow_succ', map_mul, _root_.mul_assoc]
    obtain ⟨g1, hg1, he1⟩ := expand_div_one U hWI hϖ hI σ σ' h1 f hf
    obtain ⟨g, hg, he⟩ := ih σ' τ (fun j => rfl) g1 he1
    refine ⟨g, fun α j => ?_, he⟩
    rw [hg1, hg, pow_succ', map_mul, _root_.mul_assoc]
end ReciprocityTheory.ChartRestriction.G.DVR.TG
