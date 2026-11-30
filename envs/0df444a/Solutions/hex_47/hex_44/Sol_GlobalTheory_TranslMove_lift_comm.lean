-- Prove2me | solution 1 for GlobalTheory.TranslMove.lift_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:26:26.293901+00:00
-- url     : https://prove2.me/submissions/802062f7-c1f5-40d7-a96e-da9adbd84957

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TranslMove
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A]
  {f : S' ⟶ S} {φ : A.left ⟶ G.left} (hp : IsGrpPullback A G f φ)
  {T : Over S'} {T₀ : Over S} {τ : T.left ⟶ T₀.left}
include hp
variable {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left} (h₁ : Ψ ≫ (fst T₀ G).left = (fst T A).left ≫ τ)
  (h₂ : Ψ ≫ (snd T₀ G).left = (snd T A).left ≫ φ)
include h₁ h₂
omit hp h₂ [GrpObj G] [GrpObj A]
namespace GlobalTheory.TranslMove
theorem _root_.solution {m : T ⊗ A ⟶ A} {m₀ : T₀ ⊗ G ⟶ G} (hm : Ψ ≫ m₀.left = m.left ≫ φ)
    (h₂ : Ψ ≫ (snd T₀ G).left = (snd T A).left ≫ φ) :
    (lift (fst T A) m).left ≫ Ψ = Ψ ≫ (lift (fst T₀ G) m₀).left := by
  have e₁ : ((lift (fst T A) m).left ≫ Ψ) ≫ (fst T₀ G).left = (Ψ ≫ (lift (fst T₀ G) m₀).left) ≫ (fst T₀ G).left := by
    rw [Category.assoc, Category.assoc, ← Over.comp_left, lift_fst, h₁, ← Category.assoc, ← Over.comp_left, lift_fst]
  have e₂ : ((lift (fst T A) m).left ≫ Ψ) ≫ (snd T₀ G).left = (Ψ ≫ (lift (fst T₀ G) m₀).left) ≫ (snd T₀ G).left := by
    rw [Category.assoc, Category.assoc, ← Over.comp_left, lift_snd, h₂, ← Category.assoc, ← Over.comp_left, lift_snd, hm]
  exact pullback.hom_ext e₁ e₂
end GlobalTheory.TranslMove
