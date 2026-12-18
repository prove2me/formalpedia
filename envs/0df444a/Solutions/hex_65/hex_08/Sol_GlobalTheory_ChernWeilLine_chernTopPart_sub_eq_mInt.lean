-- Prove2me | solution 1 for GlobalTheory.ChernWeilLine.chernTopPart_sub_eq_mInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:48:07.119042+00:00
-- url     : https://prove2.me/submissions/7dc772d0-26d1-4d2f-8c61-0d7b01cba1ea

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordUShimOf
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_f1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombinationStatement
import Definitions.hex_53.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopChartIndependentStatement
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialCombinationChartStatement
import Definitions.hex_93.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotentialStatement
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGramStatement
import Definitions.hex_c6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereIntersectionPolynomial
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_89.hex_cd.Thm_GlobalTheory_FlagBundle_Fr_nonempty
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_FlatLine_FlatExists_nonempty
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_b0.hex_36.Thm_GlobalTheory_SS_WeakNeron_nonempty
import Theorems.hex_7c.hex_21.Thm_GlobalTheory_SameForm_mInt_eq
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_4c.hex_86.Thm_GlobalTheory_T_chart_independent_degree_potential
import Theorems.hex_aa.hex_c9.Thm_GlobalTheory_T_chern_top_chart_independent
import Theorems.hex_50.hex_da.Thm_GlobalTheory_T_isMetricOn_line_gram
import Theorems.hex_94.hex_e8.Thm_GlobalTheory_T_potential_combination_chart
import Theorems.hex_39.hex_47.Thm_GlobalTheory_T_same_form_of_levi_combination
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_ZM_SFam_nonempty
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped Classical
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts
  GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.ChernWeilLine
namespace GlobalTheory.ChernWeilLine
theorem _root_.solution {F : Type} [Field F] [NumberField F] {Y : Var F} {M : Man Y.dim} (I : ManIs M Y)
    {ι : Type} [Fintype ι] {Δ : ι → Y.Dv} (m : ∀ i σ, (cxSt F).Met Y σ (Δ i)) (t : ι → ℝ) (P : M.Pot)
    (a : Fin (M.n + 1)) (Q : ι → LocPot (M.X a))
    (hQ : ∀ i, IsPot (I.pt a) (m i (I.ε a)) (Q i) ∧ IsPotential (M.A a) (Q i))
    (hP : ∀ j, ∀ y ∈ ((M.A a).chart j).target, ∀ w,
      leviAt (M.A a) (P a) j y w = ∑ i, t i * leviAt (M.A a) (Q i) j y w) :
    (chernTopPart (ofDivisors Δ) (lineGram (cxSt F) fun i => m i (I.ε a))
        ((∑ i, C (t i) * X (i, 1)) ^ Y.dim) 1).real (ptsIn Y.str (I.ε a) ⊤) -
      (chernTopPart (ofDivisors Δ) (lineGram (cxSt F) fun i => m i (I.ε a))
        ((∑ i, C (t i) * X (i, 1)) ^ Y.dim) (-1)).real (ptsIn Y.str (I.ε a) ⊤) =
      mInt (M.A a) (fun _ => P a) (fun _ => 1) := by
  have hpot : IsPotential (M.A a) (InhabCalc.combPot Q t 0) :=
    InhabCalc.isPotential_combPot _ Q (fun i => (hQ i).2) t 0 fun j => contDiffOn_const
  rw [GlobalTheory.SameForm.mInt_eq (fun _ => GlobalTheory.T.same_form_of_levi_combination (M.A a) (P a) Q t (fun i => (hQ i).2) hP)]
  have hm := GlobalTheory.T.isMetricOn_line_gram I m a Q hQ
  have htop : ptsIn Y.str (I.ε a) ⊤ = Set.univ := Set.eq_univ_of_forall fun _ => mem_ptsIn_top
  rw [htop]
  exact GlobalTheory.T.chart_independent_degree_potential (M.A a) (I.pt a) (I.alg a) (fun _ => InhabCalc.combPot Q t 0) (fun _ => hpot) _
    (fun c c' y hy hy' => GlobalTheory.T.chern_top_chart_independent _ hm t c c' y hy hy' _ ((ofDivisors Δ).nonempty (under y)).choose_spec)
    (fun j c hc z hz => GlobalTheory.T.potential_combination_chart I m t a Q hQ j c hc z hz _ ((ofDivisors Δ).nonempty _).choose_spec)
end GlobalTheory.ChernWeilLine
