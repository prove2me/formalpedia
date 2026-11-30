-- Prove2me | solution 1 for GlobalTheory.TranslMove.secRel_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:24:43.083876+00:00
-- url     : https://prove2.me/submissions/6600c092-2ed4-4318-9949-e36beb330e30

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
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_VVRank_sv_of_isTwistPull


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
open GlobalTheory.VVRank
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] {φ : A.left ⟶ G.left}
  {T : Over S'} {T₀ : Over S} {L₀ : LB G.left} {L₁ : LB A.left}
variable {w : LB.Iso L₁ (L₀.pull φ)} {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left}
namespace GlobalTheory.TranslMove
theorem _root_.solution {ψ₀ : T₀ ⊗ G ⟶ T₀ ⊗ G} {m₀ : T₀ ⊗ G ⟶ G} {hm₀ : ψ₀ ≫ snd T₀ G = m₀}
    {ψ : T ⊗ A ⟶ T ⊗ A} {m : T ⊗ A ⟶ A} {hm : ψ ≫ snd T A = m} (e : ψ.left ≫ Ψ = Ψ ≫ ψ₀.left) {a b : ℤ}
    {α₀ : LB.Gen (LB.LinComb L₀ (K := Fin 2) ![(snd T₀ G).left, m₀.left] ![a, -b])}
    {α : LB.Gen (LB.LinComb L₁ (K := Fin 2) ![(snd T A).left, m.left] ![a, -b])} (hα : GenRel w Ψ α₀ α)
    {s₀ t₀ s t} (H₀ : IsTwistPull G L₀ ψ₀ m₀ hm₀ a b α₀ s₀ t₀) (H : IsTwistPull A L₁ ψ m hm a b α s t)
    (hs : SecRel w Ψ s₀ s) : SecRel w Ψ t₀ t := by
  intro Z r z J₀ J hJ₀ hJ
  rw [sv_of_isTwistPull G H₀ _ z hJ₀, sv_of_isTwistPull A H _ z hJ, hα Z r z J₀ J hJ₀ hJ, Category.assoc, ← e,
    ← Category.assoc, hs Z _ z J₀ J hJ₀ hJ, Category.assoc, ← Over.comp_left, hm, ← _root_.mul_assoc,
    ← _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul, zpow_neg, mul_right_comm _ _ (wv w z J₀ J (r ≫ m.left) ^ b),
    inv_mul_cancel_right]
end GlobalTheory.TranslMove
