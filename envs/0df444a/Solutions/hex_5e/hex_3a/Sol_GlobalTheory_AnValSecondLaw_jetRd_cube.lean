-- Prove2me | solution 1 for GlobalTheory.AnValSecondLaw.jetRd_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:47:30.101616+00:00
-- url     : https://prove2.me/submissions/3df5aee1-2383-4ccb-a24f-b9b899a6a089

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_63.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHolFamPullbackLiftOfCommonBase
import Definitions.hex_2a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CubicalReadingOneAnalyticFrame
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetRdMulInvPow
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CorrOfJetsOfAnalyticFrameProducts
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppLESpMapJetPt
import Definitions.hex_9e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameJetPointsAreExponentialJets
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetReadingLinearSubstitutionPoints
import Definitions.hex_b3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameSecondPartialLawTrivial
import Theorems.hex_f9.hex_db.Thm_GlobalTheory_AnValJetGlob_jetRd_pullGen
import Theorems.hex_df.hex_75.Thm_GlobalTheory_AnVal_isHolFam_pullback_lift
import Theorems.hex_03.hex_64.Thm_GlobalTheory_AnVal_jetPts_jetMap
import Theorems.hex_4c.hex_1a.Thm_GlobalTheory_cubical_reading_one
import Theorems.hex_c1.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_jetPt_comp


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
open GlobalTheory GlobalTheory.AnValSecondLaw
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ] {y : FrPt Xo c ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {el : Fin g ≃ Lt1 Dw} (Φ : AnPt y g ty el)
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.AnValSecondLaw
theorem _root_.solution {n : ℕ} (m : ℕ) (a b d : jO y g m n ⟶ Xo.univ.t.G)
    (P Q R : (Fin n → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (ha : Φ.toAnFr.JetMap m a.left P)
    (hb : Φ.toAnFr.JetMap m b.left Q) (hd : Φ.toAnFr.JetMap m d.left R) :
    Φ.toAnFr.JetRd m _ _ (LB.pullGen Xo.univ.t.PP.L (thφ Xo.univ.t.G (x3 Xo.univ.t.G)) thε Xo.univ.t.cub.t
      (lift a (lift b d)).left) (fun I => psumL 3 g I ∘ₗ LinearMap.pi ![P, Q, R]) := by
  obtain ⟨-, hq2, e2⟩ := (GlobalTheory.AnVal.jetPts_jetMap E H Dw l Xo c y g ty el Φ n m).2.2.1 b d Q R hb hd
  obtain ⟨hq1, e1⟩ := ha
  have hq : IsHolFam (fun v : Fin (n * g) → ℂ => (lift (Φ.e (P (colsOf n g v)))
      (lift (Φ.e (Q (colsOf n g v))) (Φ.e (R (colsOf n g v))))).left) :=
    isHolFam_pullback_lift _ _ _ Xo.univ.t.G.hom (Xo.univ.t.G ⊗ Xo.univ.t.G).hom _ _ _ y.x
      (fun v => Over.w (Φ.e (P (colsOf n g v))))
      (fun v => Over.w (lift (Φ.e (Q (colsOf n g v))) (Φ.e (R (colsOf n g v))))) hq1 hq2
  have e3 : (lift a (lift b d)).left = spMap (renN n g m : Jet ℂ (Fin 1 × Fin (n * g)) m →+* Jet ℂ (Fin n × Fin g) m) ≫
      jetPt _ hq m := by
    apply pullback.hom_ext
    · rw [Category.assoc, jetPt_comp _ hq (pullback.fst _ _) _ hq1 (fun v => congrArg Over.Hom.left (lift_fst _ _)), ← e1]
      exact congrArg Over.Hom.left (lift_fst a (lift b d))
    · rw [Category.assoc, jetPt_comp _ hq (pullback.snd _ _) _ hq2 (fun v => congrArg Over.Hom.left (lift_snd _ _)), ← e2]
      exact congrArg Over.Hom.left (lift_snd a (lift b d))
  rw [e3]
  refine GlobalTheory.AnValJetGlob.jetRd_pullGen _ _ _ _ g Φ.toAnFr n m _ _ _ _ _ _ _ hq fun v => ?_
  have := GlobalTheory.cubical_reading_one E H Dw l Xo c y g ty el Φ (P (colsOf n g v)) (Q (colsOf n g v)) (R (colsOf n g v))
  have hv : LinearMap.pi ![P, Q, R] (colsOf n g v) = ![P (colsOf n g v), Q (colsOf n g v), R (colsOf n g v)] := by
    funext i
    fin_cases i <;> rfl
  simpa only [LinearMap.comp_apply, hv] using this
end GlobalTheory.AnValSecondLaw
