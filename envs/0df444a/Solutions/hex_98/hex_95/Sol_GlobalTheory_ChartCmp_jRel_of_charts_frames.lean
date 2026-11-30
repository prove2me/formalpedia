-- Prove2me | solution 1 for GlobalTheory.ChartCmp.jRel_of_charts_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:04:34.313548+00:00
-- url     : https://prove2.me/submissions/79d664ee-58b0-4725-8f63-4f8a9b49de54

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_be.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsCoordinateRelationUniversalJetsStatement
import Definitions.hex_86.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartLawActionEqTransportedOfCoordRelStatement
import Definitions.hex_ca.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TangentDirectionTwoChartsLinearPartStatement
import Definitions.hex_d9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrderStatement
import Definitions.hex_f7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioFirstPartialLawStatement
import Definitions.hex_f5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioSecondPartialLawStatement
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioSymmetrySeriesStatement
import Definitions.hex_9e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeriesStatement
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartsWithFramesRelatedAllOrders
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_ChartCmp_isFrameG_iff
import Theorems.hex_4b.hex_f5.Thm_GlobalTheory_T_chart_law_action_eq_transported_of_coordRel
import Theorems.hex_7c.hex_40.Thm_GlobalTheory_T_exists_coordinateRelation_universalJets
import Theorems.hex_e4.hex_3c.Thm_GlobalTheory_T_frame_ratio_adjointness_series
import Theorems.hex_73.hex_a5.Thm_GlobalTheory_T_frame_ratio_first_partial_law
import Theorems.hex_7e.hex_8a.Thm_GlobalTheory_T_frame_ratio_second_partial_law
import Theorems.hex_32.hex_2c.Thm_GlobalTheory_T_frame_ratio_symmetry_series
import Theorems.hex_b6.hex_e7.Thm_GlobalTheory_T_jetFrames_differ_by_unit_each_order
import Theorems.hex_85.hex_65.Thm_GlobalTheory_T_tangentDirection_two_charts_linearPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open GlobalTheory GlobalTheory.ChartCmp
namespace GlobalTheory.ChartCmp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (V : Type) [CommRing V] [IsLocalRing V] (t : SAB H (Sp V)), Function.Surjective (t.G ⊗ t.G).hom.appTop.hom → ∀ (d : ℕ) (B B' : FB V d (𝓞 E)) (κ κ' : Type) [Fintype κ] [Fintype κ'] (tg : κ → (Sp (DualNumber V) ⟶ t.G.left)) (tg' : κ' → (Sp (DualNumber V) ⟶ t.G.left)) (uv : κ → Fin d → V) (uv' : κ' → Fin d → V) (x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G) (x' : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G) (e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m) (e' : ∀ m, FrTyG t (𝟙 (Sp V)) d x' m), IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uv x → IsChartG t (𝟙 (Sp V)) d B'.G.F B'.A.act tg' uv' x' → GlobalTheory.PowGerm.IsUnivJ t.G (Fin 1 × Fin d) x → GlobalTheory.PowGerm.IsUnivJ t.G (Fin 1 × Fin d) x' → IsFrameG t (𝟙 (Sp V)) d x B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad e → IsFrameG t (𝟙 (Sp V)) d x' B'.G.F B'.A.act B'.ph1 B'.ph2 B'.sy B'.ad e' → ∃ φ φi : Pt V 1 d, (∀ m, ∃ ε : PS V 2 d, JRel m B B' φ φi ε) ∧ ∀ (u u' : Fin d → V) (v : Sp (DualNumber V) ⟶ t.G.left), IsCombAtG t (𝟙 (Sp V)) (dirs x) u v → IsCombAtG t (𝟙 (Sp V)) (dirs x') u' v → u = (dLin φ).mulVec u' := by
  intro E _ _ _ H _ hstar V _ _ t hsurj d B B' κ κ' _ _ tg tg' uv uv' x x' e e' hc hc' hu hu' hf hf'
  obtain ⟨φ, φi, hinv, hx, -⟩ := GlobalTheory.T.exists_coordinateRelation_universalJets V t.G d x x' hu hu'
  obtain ⟨hlaw, hact⟩ := GlobalTheory.T.chart_law_action_eq_transported_of_coordRel E H V t d B B' κ κ' tg tg' uv uv' x x' φ φi hc hc' hu hinv hx
  obtain ⟨hg, h1, h2, hs, ha⟩ := (isFrameG_iff t _ d x _ _ _ _ _ _ e).1 hf
  obtain ⟨hg', h1', h2', hs', ha'⟩ := (isFrameG_iff t _ d x' _ _ _ _ _ _ e').1 hf'
  have h0 : ∀ i, MvPowerSeries.constantCoeff (φ i) = 0 := hinv.1
  refine ⟨φ, φi, fun m => ?_,
    GlobalTheory.T.tangentDirection_two_charts_linearPart E H V t d B B' κ κ' tg tg' uv uv' x x' φ hc hc' hu h0 hx⟩
  obtain ⟨ε, hε, hr⟩ := GlobalTheory.T.jetFrames_differ_by_unit_each_order E H V t d x x' e e' φ h0 hx hg hg' m
  exact ⟨ε, hinv, hε, hlaw, hact,
    GlobalTheory.T.frame_ratio_first_partial_law E H V t d B B' κ κ' tg tg' uv uv' x x' e e' φ φi m ε hc hc' hinv hx hlaw hact hg hg' hr h1 h1',
    GlobalTheory.T.frame_ratio_second_partial_law E H V t d B B' κ κ' tg tg' uv uv' x x' e e' φ φi m ε hc hc' hinv hx hlaw hact hg hg' hr h2 h2',
    GlobalTheory.T.frame_ratio_symmetry_series E H V t d B B' κ κ' tg tg' uv uv' x x' e e' φ φi m ε hc hc' hinv hx hlaw hact hg hg' hr hs hs',
    GlobalTheory.T.frame_ratio_adjointness_series E H V t d B B' κ κ' tg tg' uv uv' x x' e e' φ φi m ε hc hc' hinv hx hlaw hact hg hg' hr hstar hsurj ha ha'⟩
end GlobalTheory.ChartCmp
