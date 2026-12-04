-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.GoodModel.ref_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:02.101851+00:00
-- url     : https://prove2.me/submissions/4bc4dc39-ba74-41c8-8121-67527e6bf854

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfBaseEq
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_3b.hex_12.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_NotIsGlobalPrimePow
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.GoodModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Models GlobalTheory.Models.RankZero
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.CompanionTheory.Ar.Top.GoodModel
theorem _root_.solution {l : Level H} {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
    {T : RootTower (CMType H) (D.p + D.q)} [DecidableEq (CMType H)] (o : GoodOrigin Y T) (B : ℕ) (a : T.Comp) :
    (T.M B a).kA = (o.R a).kA ∧ (o.R a).δ = Module.finrank ℚ c.F ∧ (o.refOr a).Re.deg = 1 ∧
      Function.Bijective (o.refOr a).g ∧ (realOf o.toTowerOrigin).Pos := by
  refine ⟨by rw [(o.Or B a).kA_eq, (o.refOr a).kA_eq], by rw [(o.refOr a).δ_eq, o.ref_deg, Nat.mul_one],
    by rw [(o.refOr a).Re_deg, o.ref_deg], ⟨(o.refOr a).g.injective, ?_⟩, fun a => (o.Fx a).pos⟩
  let _ := (o.refOr a).g.toAlgebra
  have h : Module.finrank (o.Fx a).Ωf (o.R a).Ω = 1 := (o.refOr a).g_deg.trans (o.ref_deg a)
  intro x
  have hx : x ∈ (⊥ : Subalgebra (o.Fx a).Ωf (o.R a).Ω) := by
    rw [Subalgebra.bot_eq_top_iff_finrank_eq_one.2 h]; trivial
  exact Algebra.mem_bot.1 hx
end GlobalTheory.CompanionTheory.Ar.Top.GoodModel
