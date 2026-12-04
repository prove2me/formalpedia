-- Prove2me | solution 1 for GlobalTheory.ThetaValueWeight.isTwistPull_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:55:17.119181+00:00
-- url     : https://prove2.me/submissions/271b2821-8997-4c31-983a-a063f23181ce

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_c3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHomStatement
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSectionStatement
import Definitions.hex_b7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicSumTriangularFrameChangeStatement
import Definitions.hex_f7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueWeightTriangularFrame
import Theorems.hex_c3.hex_63.Thm_GlobalTheory_ThetaValueWeight_pull_liftFun
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaValueWeight
section Scale
variable {X : Scheme.{0}} (A : Over X) [GrpObj A]
private lemma twist_lemma {R₁ R₂ R₃ R₄ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
    (ρ : R₁ →+* R₄) (ψa : R₂ →+* R₃) (ρ₂ : R₃ →+* R₄) (x x' : R₁) (z z' : R₂) (c : R₄)
    (hx : ρ x = ρ₂ (ψa z)) (hx' : ρ x' = c * ρ₂ (ψa z')) :
    ρ (x * x') = c * ρ₂ (ψa (z * z')) := by
  rw [map_mul, map_mul, map_mul, hx, hx']
  ring
variable [IsCommMonObj A] (L : RigLB A)
end Scale
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.ThetaValueWeight
namespace GlobalTheory
end GlobalTheory
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaValueWeight
variable {X : Scheme.{0}} (A : Over X) [GrpObj A]
namespace GlobalTheory.ThetaValueWeight
theorem _root_.solution {L : LB A.left} {T : Over X} {ψ : T ⊗ A ⟶ T ⊗ A} {m : T ⊗ A ⟶ A}
    {hm : ψ ≫ snd T A = m} (hψ : ψ ≫ fst T A = fst T A) {a b : ℤ}
    {α : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, m.left] ![a, -b])}
    {s s₀ : LB.Sec (LPow A L b T)} {s' : LB.Sec (LPow A L a T)} (r : Γ(T.left, ⊤))
    (hs : ∀ j, s₀.f j = liftFun A _ r * s.f j) (h : IsTwistPull A L ψ m hm a b α s s') :
    IsTwistPull A L ψ m hm a b α s₀ (scaleSec A r s') := by
  unfold IsTwistPull at h ⊢
  intro j
  have e1 : (scaleSec A r s').f (fun _ => j 0) = liftFun A _ r * s'.f (fun _ => j 0) := rfl
  have e2 := hs (fun _ => j 1)
  rw [e1, e2]
  exact twist_lemma _ _ _ _ _ _ _ _ ((res_liftFun A _ r).trans (pull_liftFun A ψ hψ _ r).symm) (h j)
end GlobalTheory.ThetaValueWeight
