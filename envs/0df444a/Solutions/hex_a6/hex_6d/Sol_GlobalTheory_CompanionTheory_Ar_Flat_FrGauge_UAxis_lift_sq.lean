-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.lift_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:09:20.203154+00:00
-- url     : https://prove2.me/submissions/5ec8b780-1d90-426c-84f8-313dfb543725

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_78.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLineBundleGauge
import Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_a3.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeUnit
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} (t : SAB H X)
  {k : Type} [Field k] (x : Sp k ⟶ X)
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
theorem _root_.solution {R : Type} [CommRing R] [Algebra k R] (P Q : overAt (𝟙 (Sp k)) R ⟶ GF t x) (p q : overAt x R ⟶ t.G)
    (hp : P.left ≫ pullback.fst t.G.hom x = p.left) (hq : Q.left ≫ pullback.fst t.G.hom x = q.left) :
    (lift P Q).left ≫ sqMap t x = (lift p q).left := by
  apply pullback.hom_ext
  · show ((lift P Q).left ≫ sqMap t x) ≫ (fst t.G t.G).left = (lift p q).left ≫ (fst t.G t.G).left
    rw [sqMap, Category.assoc, ← Over.comp_left, ← Over.comp_left, lift_fst, lift_fst, ← hp]
    show (lift P Q).left ≫ (fst (GF t x) (GF t x)).left ≫ pullback.fst t.G.hom x = _
    rw [← Category.assoc, ← Over.comp_left, lift_fst]
  · show ((lift P Q).left ≫ sqMap t x) ≫ (snd t.G t.G).left = (lift p q).left ≫ (snd t.G t.G).left
    rw [sqMap, Category.assoc, ← Over.comp_left, ← Over.comp_left, lift_snd, lift_snd, ← hq]
    show (lift P Q).left ≫ (snd (GF t x) (GF t x)).left ≫ pullback.fst t.G.hom x = _
    rw [← Category.assoc, ← Over.comp_left, lift_snd]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
